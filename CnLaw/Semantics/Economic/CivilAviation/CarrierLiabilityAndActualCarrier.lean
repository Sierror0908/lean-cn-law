import CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-!
# 《中华人民共和国民用航空法》第六章第四节、第五节未覆盖条款（第136、139、141、144–147、149–151条）

- 官方法源：《中华人民共和国民用航空法》（2025年12月27日修订，2026年7月1日起施行，`cn_05_024`）。
- 覆盖范围：第六章第四节（承运人责任）与第五节（实际承运人履行航空运输的特别规定）中主线既有模型之外的全部 **10 条**未登记条款：第136、139、141、144、145、146、147、149、150、151条。
- 与主线既有模块严格互斥：不重复建模第128–135、137、138、140、142、143、148条。
- 建模要点：
  1. 第136条赔偿责任限额公布主体权责；
  2. 第139条受雇人/代理人援用赔偿限额、承运人与其受雇人/代理人总额封顶，及第3款故意或轻率丧失限额但**货物运输除外**的法定例外；
  3. 第141条不论诉讼根据均受本章条件与限额拘束且不妨碍诉权人及各自权利；
  4. 第144条连续运输中旅客索赔区段限定（含第一承运人明文全程担责例外）与行李/货物三类可诉承运人连带责任；
  5. 第145–147、149–151条缔约承运人与实际承运人界定（含授权推定）、责任范围、双向行为归责及第147条第2款/第3款单向保护、受雇人/代理人限额援用与双重赔偿封顶、程序并诉与通知参诉权。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.CarrierLiabilityAndActualCarrier

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.Economic.CivilAviation.Part2Common

/-! ## 第136条：赔偿责任限额的公布机关 -/

/-- 第136条：第134条第1款和第135条规定的赔偿责任限额，由国务院民用航空主管部门公布。 -/
@[legal_model] def art136LimitPublication :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 136, "1"⟩, "本法第一百三十四条第一款和第一百三十五条规定的赔偿责任限额，由国务院民用航空主管部门公布。"⟩
    "涉及第134条第1款或第135条法定赔偿责任限额的，须由国务院民用航空主管部门依法公布，方构成有效法定公布。"
    "仅核验第136条公布主体与适用范围，不替代第134、135条具体限额数额。"
    (externalFacts := ["属于第134条第1款或第135条规定的赔偿责任限额、由国务院民用航空主管部门公布。"])
    (fun isStatutoryLimit publishedByCaac => isStatutoryLimit.and publishedByCaac)

/-- 第136条全称充要刻画。 -/
theorem art136_limit_publication_iff (s p : FactStatus) :
    (art136LimitPublication.expected s p = .established ↔ s = .established ∧ p = .established) ∧
    (art136LimitPublication.expected s p = .negated ↔ s = .negated ∨ p = .negated) := by
  simp [art136LimitPublication, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第139条：受雇人、代理人援用责任限制与货物运输除外 -/

/-- 第139条输入事实（金额均以整数分为单位）。 -/
@[legal_model] structure Art139ServantLimitFacts where
  lossInAirTransport : FactStatus
  isServantOrAgent : FactStatus
  provedWithinScope : FactStatus
  provedIntentionalOrReckless : FactStatus
  isCargoTransport : FactStatus
  aggregateCompensationFen : Option Nat
  statutoryLimitFen : Option Nat

/-- 第139条三输出：受雇人/代理人有权援用责任限制、总额未超法定限额、适用第3款故意轻率阻却（非货运）。 -/
@[legal_auxiliary "第139条受雇人代理人责任限制三输出结构"]
structure Art139ServantLimitOutcome where
  forfeitedByIntentionalOrReckless : FactStatus
  mayInvokeLiabilityLimit : FactStatus
  aggregateWithinStatutoryCap : FactStatus
  deriving DecidableEq, Repr

/-- 第139条第1–3款：受雇人/代理人证明在受雇、代理范围内行事可援用限额且总额不超法定限额；故意或轻率致损不适用前两款，但货物运输除外。 -/
@[legal_model] def art139ServantAgentLiabilityLimit :
    LegalModel (Art139ServantLimitFacts → Art139ServantLimitOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 139, "1"⟩, "就航空运输中的损失向承运人的受雇人、代理人提起诉讼时，该受雇人、代理人证明其是在受雇、代理范围内行事的，有权援用承运人依据本法可以援用的有关赔偿责任限制的规定。"⟩
    "受雇人、代理人证明在范围内行事可援用责任限制且与承运人赔偿总额不得超过法定限额；但非货物运输中经证明系其故意或明知可能致损而轻率作为/不作为的，丧失援用权且不适用总额限制；货物运输即使存在该主观状态仍不丧失限额。"
    "金额均为整数分；不替代第138条对承运人本人的突破判定。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 139, "2"⟩, "在前款规定情形下，承运人及其受雇人、代理人的赔偿总额不得超过法定的赔偿责任限额。"⟩ "第2款赔偿总额封顶。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 139, "3"⟩, "经证明，航空运输中的损失是由于承运人的受雇人、代理人的故意或者明知可能造成损失而轻率地作为或者不作为造成的，不适用本条第一款和第二款的规定，但货物运输除外。"⟩ "第3款故意或轻率除外及货物运输反例外。"])
    (externalFacts := ["航空运输中损失、受雇人或代理人身份、举证在受雇代理范围内行事、举证故意或轻率致损、是否货物运输、赔偿总额与法定限额（分）。"])
    (fun f =>
      let forfeited := f.provedIntentionalOrReckless.and f.isCargoTransport.not
      let baseEligible := f.lossInAirTransport.and (f.isServantOrAgent.and f.provedWithinScope)
      let mayInvoke := baseEligible.and forfeited.not
      let withinCap := mayInvoke.and (optLe f.aggregateCompensationFen f.statutoryLimitFen)
      ⟨forfeited, mayInvoke, withinCap⟩)

/-- 第139条全称充要刻画。 -/
theorem art139_servant_agent_limit_iff (f : Art139ServantLimitFacts) :
    ((art139ServantAgentLiabilityLimit.expected f).forfeitedByIntentionalOrReckless = .established ↔
      f.provedIntentionalOrReckless = .established ∧ f.isCargoTransport = .negated) ∧
    ((art139ServantAgentLiabilityLimit.expected f).forfeitedByIntentionalOrReckless = .negated ↔
      f.provedIntentionalOrReckless = .negated ∨ f.isCargoTransport = .established) ∧
    ((art139ServantAgentLiabilityLimit.expected f).mayInvokeLiabilityLimit = .established ↔
      f.lossInAirTransport = .established ∧ f.isServantOrAgent = .established ∧
      f.provedWithinScope = .established ∧
      (f.provedIntentionalOrReckless = .negated ∨ f.isCargoTransport = .established)) ∧
    ((art139ServantAgentLiabilityLimit.expected f).mayInvokeLiabilityLimit = .negated ↔
      f.lossInAirTransport = .negated ∨ f.isServantOrAgent = .negated ∨
      f.provedWithinScope = .negated ∨
      (f.provedIntentionalOrReckless = .established ∧ f.isCargoTransport = .negated)) ∧
    ((art139ServantAgentLiabilityLimit.expected f).aggregateWithinStatutoryCap = .established ↔
      f.lossInAirTransport = .established ∧ f.isServantOrAgent = .established ∧
      f.provedWithinScope = .established ∧
      (f.provedIntentionalOrReckless = .negated ∨ f.isCargoTransport = .established) ∧
      ∃ tot cap, f.aggregateCompensationFen = some tot ∧ f.statutoryLimitFen = some cap ∧ tot ≤ cap) ∧
    ((art139ServantAgentLiabilityLimit.expected f).aggregateWithinStatutoryCap = .negated ↔
      f.lossInAirTransport = .negated ∨ f.isServantOrAgent = .negated ∨
      f.provedWithinScope = .negated ∨
      (f.provedIntentionalOrReckless = .established ∧ f.isCargoTransport = .negated) ∨
      ∃ tot cap, f.aggregateCompensationFen = some tot ∧ f.statutoryLimitFen = some cap ∧ cap < tot) := by
  simp [art139ServantAgentLiabilityLimit, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, optLe_eq_established_iff, optLe_eq_negated_iff,
    and_assoc, or_assoc]

/-! ## 第141条：诉讼排他性适用与诉权保留 -/

/-- 第141条：有关航空运输中发生的损失的诉讼，不论其根据如何，只能依照本法规定的条件和赔偿责任限额提出，但不妨碍谁有权提起诉讼以及他们各自的权利。 -/
@[legal_model] def art141ExclusiveConditionsAndStanding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 141, "1"⟩, "有关航空运输中发生的损失的诉讼，不论其根据如何，只能依照本法规定的条件和赔偿责任限额提出，但是不妨碍谁有权提起诉讼以及他们各自的权利。"⟩
    "凡涉航空运输损失之诉（无论违约、侵权或其他请求权基础），均受本法条件与责任限额排他拘束；同时本条不剥夺或改变有权起诉者身份及其各自实体权利。"
    "第一输出为是否受本法条件与限额拘束且符合法定条件/限额，第二输出为诉权人既有权利不受本条妨碍。"
    (externalFacts := ["属于航空运输中发生的损失之诉、符合本法规定的条件与赔偿责任限额、原告具有独立诉权与实体权利。"])
    (fun isAirLossAction meetsStatutoryConditionsAndLimits hasIndependentStanding =>
      (isAirLossAction.and meetsStatutoryConditionsAndLimits, hasIndependentStanding))

/-- 第141条全称充要刻画。 -/
theorem art141_exclusive_conditions_iff (a m s : FactStatus) :
    ((art141ExclusiveConditionsAndStanding.expected a m s).1 = .established ↔
      a = .established ∧ m = .established) ∧
    ((art141ExclusiveConditionsAndStanding.expected a m s).1 = .negated ↔
      a = .negated ∨ m = .negated) ∧
    ((art141ExclusiveConditionsAndStanding.expected a m s).2 = .established ↔ s = .established) ∧
    ((art141ExclusiveConditionsAndStanding.expected a m s).2 = .negated ↔ s = .negated) := by
  simp [art141ExclusiveConditionsAndStanding, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-! ## 第144条：连续运输的被告范围与连带责任 -/

/-- 第144条明列的连续运输索赔人身份类别。 -/
@[legal_model, legal_non_action] inductive Art144ClaimantRole where
  | passengerOrRepresentative
  | shipper
  | consignee
  deriving DecidableEq, Repr

/-- 第144条连续运输索赔人身份清单。 -/
@[legal_model] def art144ClaimantRoles : LegalModel (List Art144ClaimantRole) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 144, "3"⟩, "行李或者货物的毁灭、遗失、损坏或者延误，旅客或者托运人有权对第一承运人提起诉讼，旅客或者收货人有权对最后承运人提起诉讼，旅客、托运人和收货人均可以对发生毁灭、遗失、损坏或者延误的运输区段的承运人提起诉讼。上述承运人应当对旅客、托运人或者收货人承担连带责任。"⟩
    "行李或货物损失/延误时，旅客、托运人、收货人分别享有对不同连续承运人的诉权。"
    "旅客人身事故/延误索赔另按第2款处理。"
    [.passengerOrRepresentative, .shipper, .consignee]

/-- 第144条索赔人身份词项映射。 -/
@[legal_model] def art144ClaimantRoleTerms :
    LegalModel.EnumerationMapping art144ClaimantRoles :=
  art144ClaimantRoles.mapAtoms [
    ("旅客", .passengerOrRepresentative),
    ("托运人", .shipper),
    ("收货人", .consignee)
  ]

/-- 第144条连续运输核验输入。 -/
@[legal_model] structure Art144SuccessiveCarriageFacts where
  isSuccessiveCarriage : FactStatus
  carrierAcceptedGoodsOrPassenger : FactStatus
  isBaggageOrCargoClaim : FactStatus
  claimant : Art144ClaimantRole
  expressContractFirstCarrierFullLiability : FactStatus
  targetIsFirstCarrier : FactStatus
  targetIsLastCarrier : FactStatus
  targetIsIncidentSegmentCarrier : FactStatus

/-- 第144条三输出：该承运人受本法约束为区段订约一方、对该目标承运人可依法起诉、行李货物情形下相关承运人承担连带责任。 -/
@[legal_auxiliary "第144条连续运输三输出结构"]
structure Art144SuccessiveCarriageOutcome where
  boundForOwnSegment : FactStatus
  maySueTargetCarrier : FactStatus
  jointAndSeveralLiabilityApplies : FactStatus
  deriving DecidableEq, Repr

/-- 第144条第1–3款：连续运输各承运人就本区段受约束；旅客索赔原则上限于事故/延误区段承运人（除明文约定第一承运人全程担责外）；行李/货物索赔依主体分别可诉第一、最后及事故区段承运人并负连带责任。 -/
@[legal_model] def art144SuccessiveCarriage :
    LegalModel (Art144SuccessiveCarriageFacts → Art144SuccessiveCarriageOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 144, "1"⟩, "由几个航空承运人办理的连续运输，接受旅客、行李或者货物的每一个承运人应当受本法规定的约束，并就其根据合同办理的运输区段作为运输合同的订约一方。"⟩
    "连续运输接受运输的各承运人就本区段视为订约一方；旅客人身或延误索赔仅可诉事故/延误区段承运人（合同明文约定第一承运人全程担责时亦可诉第一承运人）；行李/货物损失或延误中，旅客可诉第一、最后或事故区段承运人，托运人可诉第一或事故区段承运人，收货人可诉最后或事故区段承运人，上述承运人承担连带责任。"
    "托运人不得对最后承运人、收货人不得对第一承运人直接依第3款起诉（除非该承运人同时是事故区段承运人）。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 144, "2"⟩, "对前款规定的连续运输，除合同明文约定第一承运人应当对全程运输承担责任外，旅客或者任何行使其索赔权利的人只能对发生事故或者延误的运输区段的承运人提起诉讼。"⟩ "第2款旅客索赔区段限定及第一承运人明文例外。",
      .related art144ClaimantRoles.reading.source "第3款行李或货物三类被告与连带责任。"])
    (externalFacts := ["属于多个承运人办理的连续运输、目标承运人接受运输、是否行李或货物索赔、索赔人身份、是否合同明文约定第一承运人全程担责、目标承运人区段位置。"])
    (fun f =>
      let bound := f.isSuccessiveCarriage.and f.carrierAcceptedGoodsOrPassenger
      let passengerBranch :=
        f.isBaggageOrCargoClaim.not.and
          (f.targetIsIncidentSegmentCarrier.or
            (f.expressContractFirstCarrierFullLiability.and f.targetIsFirstCarrier))
      let cargoTargetAllowed :=
        match f.claimant with
        | .passengerOrRepresentative =>
          f.targetIsFirstCarrier.or (f.targetIsLastCarrier.or f.targetIsIncidentSegmentCarrier)
        | .shipper =>
          f.targetIsFirstCarrier.or f.targetIsIncidentSegmentCarrier
        | .consignee =>
          f.targetIsLastCarrier.or f.targetIsIncidentSegmentCarrier
      let cargoBranch := f.isBaggageOrCargoClaim.and cargoTargetAllowed
      let maySue := bound.and (passengerBranch.or cargoBranch)
      let jointLiability := bound.and cargoBranch
      ⟨bound, maySue, jointLiability⟩)

/-- 第144条全称充要刻画（含旅客分支与行李/货物三主体分流）。 -/
theorem art144_successive_carriage_iff (f : Art144SuccessiveCarriageFacts) :
    ((art144SuccessiveCarriage.expected f).boundForOwnSegment = .established ↔
      f.isSuccessiveCarriage = .established ∧ f.carrierAcceptedGoodsOrPassenger = .established) ∧
    ((art144SuccessiveCarriage.expected f).boundForOwnSegment = .negated ↔
      f.isSuccessiveCarriage = .negated ∨ f.carrierAcceptedGoodsOrPassenger = .negated) ∧
    ((art144SuccessiveCarriage.expected f).jointAndSeveralLiabilityApplies = .established ↔
      f.isSuccessiveCarriage = .established ∧ f.carrierAcceptedGoodsOrPassenger = .established ∧
      f.isBaggageOrCargoClaim = .established ∧
      (match f.claimant with
       | .passengerOrRepresentative =>
         f.targetIsFirstCarrier = .established ∨ f.targetIsLastCarrier = .established ∨
         f.targetIsIncidentSegmentCarrier = .established
       | .shipper =>
         f.targetIsFirstCarrier = .established ∨ f.targetIsIncidentSegmentCarrier = .established
       | .consignee =>
         f.targetIsLastCarrier = .established ∨ f.targetIsIncidentSegmentCarrier = .established)) ∧
    ((art144SuccessiveCarriage.expected f).jointAndSeveralLiabilityApplies = .negated ↔
      f.isSuccessiveCarriage = .negated ∨ f.carrierAcceptedGoodsOrPassenger = .negated ∨
      f.isBaggageOrCargoClaim = .negated ∨
      (match f.claimant with
       | .passengerOrRepresentative =>
         f.targetIsFirstCarrier = .negated ∧ f.targetIsLastCarrier = .negated ∧
         f.targetIsIncidentSegmentCarrier = .negated
       | .shipper =>
         f.targetIsFirstCarrier = .negated ∧ f.targetIsIncidentSegmentCarrier = .negated
       | .consignee =>
         f.targetIsLastCarrier = .negated ∧ f.targetIsIncidentSegmentCarrier = .negated)) ∧
    ((art144SuccessiveCarriage.expected f).maySueTargetCarrier = .established ↔
      f.isSuccessiveCarriage = .established ∧ f.carrierAcceptedGoodsOrPassenger = .established ∧
      ((f.isBaggageOrCargoClaim = .negated ∧
        (f.targetIsIncidentSegmentCarrier = .established ∨
          (f.expressContractFirstCarrierFullLiability = .established ∧
           f.targetIsFirstCarrier = .established))) ∨
       (f.isBaggageOrCargoClaim = .established ∧
        (match f.claimant with
         | .passengerOrRepresentative =>
           f.targetIsFirstCarrier = .established ∨ f.targetIsLastCarrier = .established ∨
           f.targetIsIncidentSegmentCarrier = .established
         | .shipper =>
           f.targetIsFirstCarrier = .established ∨ f.targetIsIncidentSegmentCarrier = .established
         | .consignee =>
           f.targetIsLastCarrier = .established ∨ f.targetIsIncidentSegmentCarrier = .established)))) ∧
    ((art144SuccessiveCarriage.expected f).maySueTargetCarrier = .negated ↔
      f.isSuccessiveCarriage = .negated ∨ f.carrierAcceptedGoodsOrPassenger = .negated ∨
      ((f.isBaggageOrCargoClaim = .established ∨
        (f.targetIsIncidentSegmentCarrier = .negated ∧
          (f.expressContractFirstCarrierFullLiability = .negated ∨
           f.targetIsFirstCarrier = .negated))) ∧
       (f.isBaggageOrCargoClaim = .negated ∨
        (match f.claimant with
         | .passengerOrRepresentative =>
           f.targetIsFirstCarrier = .negated ∧ f.targetIsLastCarrier = .negated ∧
           f.targetIsIncidentSegmentCarrier = .negated
         | .shipper =>
           f.targetIsFirstCarrier = .negated ∧ f.targetIsIncidentSegmentCarrier = .negated
         | .consignee =>
           f.targetIsLastCarrier = .negated ∧ f.targetIsIncidentSegmentCarrier = .negated)))) := by
  cases hc : f.claimant <;>
    simp [art144SuccessiveCarriage, hc, FactStatus.and_eq_established_iff, and_eq_negated_iff,
      or_eq_established_iff, FactStatus.or_eq_negated_iff, not_eq_established_iff,
      not_eq_negated_iff, and_assoc, or_assoc]

/-! ## 第145–147条：缔约承运人与实际承运人的界定、责任范围与双向行为归责 -/

/-- 第145条输入事实。 -/
@[legal_model] structure Art145CarrierIdentityFacts where
  contractedInOwnNameWithPassengerOrShipperOrAgent : FactStatus
  governedByChapterSix : FactStatus
  performsAllOrPartOfContractedCarriage : FactStatus
  isSuccessiveCarriage : FactStatus
  contraryEvidenceAgainstAuthorization : FactStatus

/-- 第145条双输出：属于缔约承运人、属于实际承运人（无相反证据时推定存在缔约承运人授权）。 -/
@[legal_auxiliary "第145条缔约与实际承运人认定双输出"]
structure Art145CarrierIdentityOutcome where
  isContractingCarrier : FactStatus
  isActualCarrier : FactStatus
  deriving DecidableEq, Repr

/-- 第145条第1–2款：缔约承运人与实际承运人的法定构成要件及授权推定规则。 -/
@[legal_model] def art145CarrierDefinitions :
    LegalModel (Art145CarrierIdentityFacts → Art145CarrierIdentityOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 145, "1"⟩, "本法所称缔约承运人，是指以本人名义与旅客或者托运人，或者与旅客或者托运人的代理人，订立本章调整的航空运输合同的人。"⟩
    "缔约承运人须以本人名义订立第六章调整的航空运输合同；实际承运人须履行全部或部分运输、非连续运输且无推翻授权的相反证据。"
    "无相反证据时授权视为存在；连续运输承运人排除在实际承运人之外。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 145, "2"⟩, "本法所称实际承运人，是指根据缔约承运人的授权，履行前款全部或者部分运输，并且不是从事本法规定的连续运输的人；在没有相反证据的情况下，此种授权被认为是存在的。"⟩ "第2款实际承运人界定与授权推定。"])
    (externalFacts := ["以本人名义订立合同、受第六章调整、实际履行全部或部分运输、是否连续运输、是否存在推翻授权的相反证据。"])
    (fun f =>
      ⟨f.contractedInOwnNameWithPassengerOrShipperOrAgent.and f.governedByChapterSix,
       f.performsAllOrPartOfContractedCarriage.and
         (f.isSuccessiveCarriage.not.and f.contraryEvidenceAgainstAuthorization.not)⟩)

/-- 第145条全称充要刻画。 -/
theorem art145_carrier_definitions_iff (f : Art145CarrierIdentityFacts) :
    ((art145CarrierDefinitions.expected f).isContractingCarrier = .established ↔
      f.contractedInOwnNameWithPassengerOrShipperOrAgent = .established ∧
      f.governedByChapterSix = .established) ∧
    ((art145CarrierDefinitions.expected f).isContractingCarrier = .negated ↔
      f.contractedInOwnNameWithPassengerOrShipperOrAgent = .negated ∨
      f.governedByChapterSix = .negated) ∧
    ((art145CarrierDefinitions.expected f).isActualCarrier = .established ↔
      f.performsAllOrPartOfContractedCarriage = .established ∧
      f.isSuccessiveCarriage = .negated ∧
      f.contraryEvidenceAgainstAuthorization = .negated) ∧
    ((art145CarrierDefinitions.expected f).isActualCarrier = .negated ↔
      f.performsAllOrPartOfContractedCarriage = .negated ∨
      f.isSuccessiveCarriage = .established ∨
      f.contraryEvidenceAgainstAuthorization = .established) := by
  simp [art145CarrierDefinitions, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第146条：除本节另有规定外，缔约承运人对合同约定的全部运输负责，实际承运人对其履行的运输负责。 -/
@[legal_model] def art146CarrierResponsibilityScope :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 146, "1"⟩, "除本节另有规定外，缔约承运人和实际承运人都应当受本章规定的约束。缔约承运人应当对合同约定的全部运输负责。实际承运人应当对其履行的运输负责。"⟩
    "除非第五节另有特别规定，缔约承运人就合同约定全程担责，实际承运人仅就其实际履行区段担责。"
    "第一输出为缔约承运人负责，第二输出为实际承运人负责。"
    (externalFacts := ["无第五节除外特别规定、属于合同约定运输范围、属于实际承运人履行的运输范围。"])
    (fun noSectionException withinContractedCarriage withinPerformedCarriage =>
      (noSectionException.and withinContractedCarriage,
       noSectionException.and withinPerformedCarriage))

/-- 第146条全称充要刻画。 -/
theorem art146_responsibility_scope_iff (e c p : FactStatus) :
    ((art146CarrierResponsibilityScope.expected e c p).1 = .established ↔
      e = .established ∧ c = .established) ∧
    ((art146CarrierResponsibilityScope.expected e c p).1 = .negated ↔
      e = .negated ∨ c = .negated) ∧
    ((art146CarrierResponsibilityScope.expected e c p).2 = .established ↔
      e = .established ∧ p = .established) ∧
    ((art146CarrierResponsibilityScope.expected e c p).2 = .negated ↔
      e = .negated ∨ p = .negated) := by
  simp [art146CarrierResponsibilityScope, FactStatus.and_eq_established_iff, and_eq_negated_iff]

/-- 第147条双向归责与单向保护核验输入。 -/
@[legal_model] structure Art147AttributionFacts where
  actualCarrierOrScopedStaffConduct : FactStatus
  relatedToActualCarriageObligation : FactStatus
  contractingCarrierOrScopedStaffConduct : FactStatus
  exceedsStatutoryLiabilityLimit : FactStatus
  isSpecialAgreementOrArt137Declaration : FactStatus
  actualCarrierConsented : FactStatus

/-- 第147条三输出：归责于缔约承运人、归责于实际承运人（不超法定限额）、特别协议或第137条声明约束实际承运人。 -/
@[legal_auxiliary "第147条双向归责三输出结构"]
structure Art147AttributionOutcome where
  attributedToContractingCarrier : FactStatus
  attributedToActualCarrierWithinLimit : FactStatus
  specialTermBindsActualCarrier : FactStatus
  deriving DecidableEq, Repr

/-- 第147条第1–3款：实际承运人行为视为缔约承运人行为；缔约承运人行为视为实际承运人行为但实际承运人不因此承担超限额责任；特别协议或第137条利益声明非经实际承运人同意不约束实际承运人。 -/
@[legal_model] def art147MutualAttribution :
    LegalModel (Art147AttributionFacts → Art147AttributionOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 147, "1"⟩, "实际承运人的作为和不作为，实际承运人的受雇人、代理人在受雇、代理范围内实施的与实际承运人履行运输义务有关的行为，视为缔约承运人的行为，相应法律后果由缔约承运人承担。"⟩
    "实际承运人及其范围内受雇人、代理人与履行运输有关的行为归责于缔约承运人；反向归责于实际承运人时不得令其承担超过法定赔偿责任限额的责任；缔约承运人额外义务、弃权特别协议或第137条声明须经实际承运人同意方约束实际承运人。"
    "体现第147条显著的非对称保护结构。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 147, "2"⟩, "缔约承运人的作为和不作为，缔约承运人的受雇人、代理人在受雇、代理范围内实施的与实际承运人履行运输义务有关的行为，视为实际承运人的行为，相应法律后果由实际承运人承担；但是，实际承运人不因缔约承运人及其受雇人、代理人的行为而承担超过法定赔偿责任限额的责任。"⟩ "第2款反向归责及不超限额但书。",
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 147, "3"⟩, "任何有关缔约承运人承担本章未规定的义务或者放弃本章赋予的权利的特别协议，或者任何有关依照本法第一百三十七条规定所作的在目的地点交付时利益的特别声明，除经实际承运人同意外，均不得影响实际承运人。"⟩ "第3款特别协议与第137条声明须经实际承运人同意。"])
    (externalFacts := ["实际承运人方行为、与实际履行义务相关、缔约承运人方行为、是否超法定限额、是否特别协议或第137条声明、实际承运人同意与否。"])
    (fun f =>
      ⟨f.actualCarrierOrScopedStaffConduct.and f.relatedToActualCarriageObligation,
       f.contractingCarrierOrScopedStaffConduct.and
         (f.relatedToActualCarriageObligation.and f.exceedsStatutoryLiabilityLimit.not),
       f.isSpecialAgreementOrArt137Declaration.and f.actualCarrierConsented⟩)

/-- 第147条全称充要刻画。 -/
theorem art147_mutual_attribution_iff (f : Art147AttributionFacts) :
    ((art147MutualAttribution.expected f).attributedToContractingCarrier = .established ↔
      f.actualCarrierOrScopedStaffConduct = .established ∧
      f.relatedToActualCarriageObligation = .established) ∧
    ((art147MutualAttribution.expected f).attributedToContractingCarrier = .negated ↔
      f.actualCarrierOrScopedStaffConduct = .negated ∨
      f.relatedToActualCarriageObligation = .negated) ∧
    ((art147MutualAttribution.expected f).attributedToActualCarrierWithinLimit = .established ↔
      f.contractingCarrierOrScopedStaffConduct = .established ∧
      f.relatedToActualCarriageObligation = .established ∧
      f.exceedsStatutoryLiabilityLimit = .negated) ∧
    ((art147MutualAttribution.expected f).attributedToActualCarrierWithinLimit = .negated ↔
      f.contractingCarrierOrScopedStaffConduct = .negated ∨
      f.relatedToActualCarriageObligation = .negated ∨
      f.exceedsStatutoryLiabilityLimit = .established) ∧
    ((art147MutualAttribution.expected f).specialTermBindsActualCarrier = .established ↔
      f.isSpecialAgreementOrArt137Declaration = .established ∧
      f.actualCarrierConsented = .established) ∧
    ((art147MutualAttribution.expected f).specialTermBindsActualCarrier = .negated ↔
      f.isSpecialAgreementOrArt137Declaration = .negated ∨
      f.actualCarrierConsented = .negated) := by
  simp [art147MutualAttribution, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-! ## 第149–151条：实际运输受雇人限额援用、双重总额封顶与程序并诉 -/

/-- 第149条：实际承运人或缔约承运人的受雇人、代理人证明在范围内行事，就实际承运人履行的运输有权援用第134、135条限额，但法定不得援用者除外。 -/
@[legal_model] def art149ActualCarriageStaffLimit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 149, "1"⟩, "实际承运人的受雇人、代理人或者缔约承运人的受雇人、代理人，证明其是在受雇、代理范围内行事的，就实际承运人履行的运输而言，有权援用本法第一百三十四条、第一百三十五条有关赔偿责任限制的规定，但是依照本法规定不得援用赔偿责任限制规定的除外。"⟩
    "实际承运人或缔约承运人的受雇人、代理人就实际承运人履行的运输证明在范围内行事且不存在法定不得援用事由（如第139条第3款非货运故意轻率）时，有权援用第134、135条限额。"
    "是否属于法定不得援用事由可衔接第139条第3款核定。"
    (externalFacts := ["属于实际或缔约承运人受雇人或代理人、证明在范围内行事、针对实际承运人履行的运输、存在法定不得援用限制的事由。"])
    (fun isStaffOfEitherCarrier provedWithinScope forActualCarriage barredByStatute =>
      isStaffOfEitherCarrier.and
        (provedWithinScope.and (forActualCarriage.and barredByStatute.not)))

/-- 第149条全称充要刻画。 -/
theorem art149_actual_carriage_staff_limit_iff (s p a b : FactStatus) :
    (art149ActualCarriageStaffLimit.expected s p a b = .established ↔
      s = .established ∧ p = .established ∧ a = .established ∧ b = .negated) ∧
    (art149ActualCarriageStaffLimit.expected s p a b = .negated ↔
      s = .negated ∨ p = .negated ∨ a = .negated ∨ b = .established) := by
  simp [art149ActualCarriageStaffLimit, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

/-- 第150条双重封顶输入（金额均为整数分）。 -/
@[legal_model] structure Art150DualCapFacts where
  isActualCarrierPerformed : FactStatus
  aggregateCompensationFen : Option Nat
  maxRecoverableFromEitherCarrierFen : Option Nat
  individualCompensationFen : Option Nat
  individualApplicableLimitFen : Option Nat

/-- 第150条双输出：全体赔偿总额未超可从两承运人任一方获得的最高数额、单方承担未超对其适用的责任限额。 -/
@[legal_auxiliary "第150条双重赔偿封顶双输出"]
structure Art150DualCapOutcome where
  aggregateWithinMaxCap : FactStatus
  individualWithinOwnLimit : FactStatus
  bothCapsSatisfied : FactStatus
  deriving DecidableEq, Repr

/-- 第150条：实际承运人、缔约承运人及其范围内受雇人、代理人的赔偿总额与单方责任双重封顶。 -/
@[legal_model] def art150AggregateAndIndividualCaps :
    LegalModel (Art150DualCapFacts → Art150DualCapOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 150, "1"⟩, "对于实际承运人履行的运输，实际承运人、缔约承运人以及他们的在受雇、代理范围内行事的受雇人、代理人的赔偿总额，不得超过依照本法得以从缔约承运人或者实际承运人获得赔偿的最高数额；同时，其中任何人都不承担超过对其适用的赔偿责任限额。"⟩
    "实际承运人履行运输时须同时满足两重上限：全体赔偿总额不得超过可从缔约或实际承运人获得的最高数额，且各主体单独承担不得超过对其自身适用的限额。"
    "金额单位均为整数分，任一数额缺省均保留 `.undetermined`。"
    (externalFacts := ["属于实际承运人履行的运输、全体赔偿总额、可从两承运人获得的最高数额、单方承担额、单方适用限额（分）。"])
    (fun f =>
      let aggCap := optLe f.aggregateCompensationFen f.maxRecoverableFromEitherCarrierFen
      let indCap := optLe f.individualCompensationFen f.individualApplicableLimitFen
      ⟨f.isActualCarrierPerformed.and aggCap,
       f.isActualCarrierPerformed.and indCap,
       f.isActualCarrierPerformed.and (aggCap.and indCap)⟩)

/-- 第150条全称充要刻画。 -/
theorem art150_aggregate_and_individual_caps_iff (f : Art150DualCapFacts) :
    ((art150AggregateAndIndividualCaps.expected f).aggregateWithinMaxCap = .established ↔
      f.isActualCarrierPerformed = .established ∧
      ∃ tot hi, f.aggregateCompensationFen = some tot ∧
        f.maxRecoverableFromEitherCarrierFen = some hi ∧ tot ≤ hi) ∧
    ((art150AggregateAndIndividualCaps.expected f).aggregateWithinMaxCap = .negated ↔
      f.isActualCarrierPerformed = .negated ∨
      ∃ tot hi, f.aggregateCompensationFen = some tot ∧
        f.maxRecoverableFromEitherCarrierFen = some hi ∧ hi < tot) ∧
    ((art150AggregateAndIndividualCaps.expected f).individualWithinOwnLimit = .established ↔
      f.isActualCarrierPerformed = .established ∧
      ∃ ind lim, f.individualCompensationFen = some ind ∧
        f.individualApplicableLimitFen = some lim ∧ ind ≤ lim) ∧
    ((art150AggregateAndIndividualCaps.expected f).individualWithinOwnLimit = .negated ↔
      f.isActualCarrierPerformed = .negated ∨
      ∃ ind lim, f.individualCompensationFen = some ind ∧
        f.individualApplicableLimitFen = some lim ∧ lim < ind) ∧
    ((art150AggregateAndIndividualCaps.expected f).bothCapsSatisfied = .established ↔
      f.isActualCarrierPerformed = .established ∧
      (∃ tot hi, f.aggregateCompensationFen = some tot ∧
        f.maxRecoverableFromEitherCarrierFen = some hi ∧ tot ≤ hi) ∧
      (∃ ind lim, f.individualCompensationFen = some ind ∧
        f.individualApplicableLimitFen = some lim ∧ ind ≤ lim)) ∧
    ((art150AggregateAndIndividualCaps.expected f).bothCapsSatisfied = .negated ↔
      f.isActualCarrierPerformed = .negated ∨
      (∃ tot hi, f.aggregateCompensationFen = some tot ∧
        f.maxRecoverableFromEitherCarrierFen = some hi ∧ hi < tot) ∨
      (∃ ind lim, f.individualCompensationFen = some ind ∧
        f.individualApplicableLimitFen = some lim ∧ lim < ind)) := by
  simp [art150AggregateAndIndividualCaps, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    optLe_eq_established_iff, optLe_eq_negated_iff]

/-- 第151条明列的对实际承运人履行运输提起诉讼的三种被告选择模式。 -/
@[legal_model, legal_non_action] inductive Art151DefendantSelection where
  | actualOnly
  | contractingOnly
  | bothCarriers
  deriving DecidableEq, Repr

/-- 第151条三种起诉模式清单。 -/
@[legal_model] def art151DefendantSelections : LegalModel (List Art151DefendantSelection) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 151, "1"⟩, "对实际承运人履行的运输提起的诉讼，可以分别对实际承运人或者缔约承运人提起，也可以同时对实际承运人和缔约承运人提起；被提起诉讼的承运人有权要求另一承运人参加诉讼。"⟩
    "原告对实际承运人履行的运输可单独诉实际承运人、单独诉缔约承运人或同时起诉双方。"
    "被诉一方有权要求另一承运人参加诉讼，且不影响两承运人内部权义。"
    [.actualOnly, .contractingOnly, .bothCarriers]

/-- 第151条起诉模式词项映射。 -/
@[legal_model] def art151DefendantSelectionTerms :
    LegalModel.EnumerationMapping art151DefendantSelections :=
  art151DefendantSelections.mapAtoms [
    ("分别对实际承运人", .actualOnly),
    ("或者缔约承运人提起", .contractingOnly),
    ("同时对实际承运人和缔约承运人提起", .bothCarriers)
  ]

/-- 第151条第1–2款：三种被告选择均合法、被诉承运人要求另一方参诉权（仅单独被诉时需要并诉）、不影响内部权义。 -/
@[legal_model] def art151SuitJoinderAndInternalRights :
    LegalModel (FactStatus → Art151DefendantSelection → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    art151DefendantSelections.reading.source
    "对实际承运人履行运输提起的诉讼，三种被告组合均合法；单独起诉一方时，被诉方享有要求另一承运人参加诉讼的权利；除参诉规则外不影响两承运人之间原有权利义务。"
    "三输出分别为：起诉被告选择合法、被诉方有权要求另一承运人参加诉讼、两承运人内部既定权利义务保持不受本节影响。"
    (supporting := [
      .related ⟨⟨.registered "cn_05_024", "2026-07-01", .ordinary 151, "2"⟩, "除前款规定外，本节规定不影响实际承运人和缔约承运人之间的权利、义务。"⟩ "第2款不影响内部权利义务。"])
    (externalFacts := ["属于对实际承运人履行运输提起的诉讼、选择的被告组合、两承运人之间存在既定内部权利义务。"])
    (fun isActualCarriageSuit selection hasInternalRights =>
      let mayDemandJoinder :=
        match selection with
        | .actualOnly | .contractingOnly => isActualCarriageSuit
        | .bothCarriers => .negated
      (isActualCarriageSuit, mayDemandJoinder, hasInternalRights))

/-- 第151条全称充要刻画。 -/
theorem art151_suit_joinder_iff (a : FactStatus) (sel : Art151DefendantSelection) (i : FactStatus) :
    ((art151SuitJoinderAndInternalRights.expected a sel i).1 = .established ↔ a = .established) ∧
    ((art151SuitJoinderAndInternalRights.expected a sel i).1 = .negated ↔ a = .negated) ∧
    ((art151SuitJoinderAndInternalRights.expected a sel i).2.1 = .established ↔
      a = .established ∧ (sel = .actualOnly ∨ sel = .contractingOnly)) ∧
    ((art151SuitJoinderAndInternalRights.expected a sel i).2.1 = .negated ↔
      a = .negated ∨ sel = .bothCarriers) ∧
    ((art151SuitJoinderAndInternalRights.expected a sel i).2.2 = .established ↔ i = .established) ∧
    ((art151SuitJoinderAndInternalRights.expected a sel i).2.2 = .negated ↔ i = .negated) := by
  cases sel <;> cases a <;> cases i <;> decide

end CnLaw.Semantics.Economic.CivilAviation.CarrierLiabilityAndActualCarrier
