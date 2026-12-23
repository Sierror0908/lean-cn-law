import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国铁路法》第17条第1款、第18条（2015-04-24第二次修正并施行）

先核算单笔损失的限额，再识别免责原因，最后合并承运范围与责任。
最高法《关于审理铁路运输损害赔偿案件若干问题的解释》第三条按2020-12-23修正版
（2021-01-01起施行）另列。只算铁路运输企业的责任，保险人给付与追偿另审。
https://source.nra.gov.cn/xxgk/gkml/ztjg/gfzd/fl/202111/t20211111_261214.shtml
https://www.sdcourt.gov.cn/bzzhfy/373858/373864/6722096/index.html
-/

namespace CnLaw.Semantics.Economic.Railway.LossCompensation
open CnLaw CnLaw.Organization

/-! ## 第17条第1款两项。金额均为整数分，缺失限额与零分不同。 -/

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_009", "2015-04-24", 17, "1"⟩
  quotation := "铁路运输企业应当对承运的货物、包裹、行李自接受承运时起到交付时止发生的灭失、短少、变质、污染或者损坏，承担赔偿责任：\n（一）托运人或者旅客根据自愿申请办理保价运输的，按照实际损失赔偿，但最高不超过保价额。\n（二）未按保价运输承运的，按照实际损失赔偿，但最高不超过国务院铁路主管部门规定的赔偿限额；如果损失是由于铁路运输企业的故意或者重大过失造成的，不适用赔偿限额的规定，按照实际损失赔偿。"

/-- 保价须已核定自愿申请办理；未保价时输入依法核定的主管部门限额。 -/
@[legal_model, legal_non_action] inductive Carriage where
  | declared (valueFen : Option Nat)
  | ordinary (limitFen : Option Nat)
  | unresolved
  deriving DecidableEq

attribute [legal_auxiliary "保价运输方式及可选保价额（分），用于限额核算建模"] Carriage.declared
attribute [legal_auxiliary "未保价运输方式及可选限额（分），用于限额核算建模"] Carriage.ordinary
attribute [legal_auxiliary "承运方式待核状态，用于缺证保守判断"] Carriage.unresolved

/-- 只读两项文字的比较基线。fault 指故意或重大过失造成该笔损失。 -/
@[legal_model] def textAmount (loss : Nat) (fault : FactStatus) : Carriage → Option Nat
  | .declared value => value.map (min loss)
  | .ordinary limit => match fault with
    | .established => some loss
    | .negated => limit.map (min loss)
    | .undetermined => none
  | .unresolved => none

@[legal_model] def textReading : LegalModel (Nat → FactStatus → Carriage → Option Nat) :=
  ⟨{ source := art17
     methods := [.literal]
     conclusion := "第（二）项明列故意或重大过失致损的例外，第（一）项单读只写保价额上限。"
     scopeNote := "仅作条文对照，不能据此裁断保价运输中的重大过失案件。"
     assumptions := ["按分计算，未核定的必要输入不代入默认值。"]
     externalFacts := ["实际损失、承运方式、适用限额及过错与损失的因果关系。"] }, textAmount⟩

@[legal_source] def interpretation3 : LawSource.SourceText where
  provision := ⟨.pending "spc-railway-damages-2020" "最高人民法院关于审理铁路运输损害赔偿案件若干问题的解释",
    "2020-12-23", 3, "2"⟩
  quotation := "如果损失是因铁路运输企业的故意或者重大过失造成的，比照铁路法第十七条第一款（二）项的规定，不受保价额的限制，按照实际损失赔偿。"

/-- 解释适用时，两种承运方式均可解除上限；方式未定时也无需查明已失去作用的限额。 -/
@[legal_model] def amount (loss : Nat) (fault : FactStatus) (mode : Carriage) : Option Nat :=
  match fault with
  | .established => some loss
  | .negated => textAmount loss .negated mode
  | .undetermined => none

@[legal_model] def amountReading : LegalModel (Nat → FactStatus → Carriage → Option Nat) :=
  ⟨{ source := art17
     methods := [.literal, .systematic]
     supporting := [⟨interpretation3, .authoritativeInterpretation, "第三条第二段将解除限额规则扩至保价运输。"⟩]
     conclusion := "两种方式均按实际损失与对应上限取小，故意或重大过失致损时全赔。"
     scopeNote := "适用该解释且责任已成立时的金额，不计算保险赔付。"
     assumptions := ["过错因果待核时暂缓定额，即使两种计算可能同额。"]
     externalFacts := ["解释的时际适用、实际损失、承运方式、限额和过错因果。"] }, amount⟩

/-- 有明确上限且无解限事由时，两种方式全赔的充要条件相同，包括等额点。 -/
theorem capped_full_iff (loss cap : Nat) :
    (amount loss .negated (.declared (some cap)) = some loss ↔ loss ≤ cap) ∧
    (amount loss .negated (.ordinary (some cap)) = some loss ↔ loss ≤ cap) := by
  simp [amount, textAmount]
  omega

/-- 解释相对单读第（一）项改变金额的精确区间。 -/
theorem declared_difference_iff (loss cap : Nat) :
    amount loss .established (.declared (some cap)) ≠
      textAmount loss .established (.declared (some cap)) ↔ cap < loss := by
  simp [amount, textAmount]
  omega

theorem fault_removes_limit (loss : Nat) (mode : Carriage) :
    amount loss .established mode = some loss := by rfl

theorem pending_iff (loss : Nat) (f : FactStatus) (m : Carriage) :
    amount loss f m = none ↔ f = .undetermined ∨
      (f = .negated ∧ (m = .unresolved ∨ m = .declared none ∨ m = .ordinary none)) := by
  cases f <;> cases m <;> simp [amount, textAmount]

/-! ## 第18条。各字段指本文所列原因与同一损失之间的归因，不是原因事实单纯存在。 -/

@[legal_source] def art18 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_009", "2015-04-24", 18, "1"⟩
  quotation := "由于下列原因造成的货物、包裹、行李损失的，铁路运输企业不承担赔偿责任：\n（一）不可抗力。\n（二）货物或者包裹、行李中的物品本身的自然属性，或者合理损耗。\n（三）托运人、收货人或者旅客的过错。"

@[legal_model] structure Causes where
  forceMajeure : FactStatus
  inherentNature : FactStatus
  reasonableLoss : FactStatus
  consignorFault : FactStatus
  consigneeFault : FactStatus
  passengerFault : FactStatus

@[legal_model] def exemption (c : Causes) : FactStatus :=
  c.forceMajeure.or (c.inherentNature.or (c.reasonableLoss.or
    (c.consignorFault.or (c.consigneeFault.or c.passengerFault))))

@[legal_model] def exemptionReading : LegalModel (Causes → FactStatus) :=
  ⟨{ source := art18
     methods := [.literal]
     conclusion := "三项为选择关系，第二项的两种原因、第三项的三类主体过错各自可以成立。"
     scopeNote := "仅识别免责原因，不据此自动分配混合原因的比例。"
     externalFacts := ["六种事由对该笔损失的因果认定，合理损耗的判断。"] }, exemption⟩

@[legal_auxiliary "三值析取成立的辅助定理"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem exemption_iff (c : Causes) :
    exemption c = .established ↔ c.forceMajeure = .established ∨
      c.inherentNature = .established ∨ c.reasonableLoss = .established ∨
      c.consignorFault = .established ∨ c.consigneeFault = .established ∨
      c.passengerFault = .established := by
  simp only [exemption, or_established]

theorem no_exemption_iff (c : Causes) :
    exemption c = .negated ↔ c.forceMajeure = .negated ∧
      c.inherentNature = .negated ∧ c.reasonableLoss = .negated ∧
      c.consignorFault = .negated ∧ c.consigneeFault = .negated ∧
      c.passengerFault = .negated := by
  simp only [exemption, FactStatus.or_eq_negated_iff]

/-! ## 合并判断。区分不在范围、免责、混合原因、事实待核、责任成立但数额未定。 -/

@[legal_model] structure Claim where
  railwayCarrier : FactStatus
  goodsParcelOrBaggage : FactStatus
  acceptanceThroughDelivery : FactStatus
  lossShortageDeteriorationContaminationOrDamage : FactStatus
  causes : Causes
  intentCaused : FactStatus
  grossNegligenceCaused : FactStatus
  mode : Carriage
  lossFen : Nat

@[legal_model, legal_non_action] inductive Outcome where
  | outside | exempt | competingCauses | pending
  | liable (amountFen : Option Nat)
  deriving DecidableEq

attribute [legal_auxiliary "不在承运责任范围内的裁断状态"] Outcome.outside
attribute [legal_auxiliary "成立法定免责事由的裁断状态"] Outcome.exempt
attribute [legal_auxiliary "免责事由与故意或重大过失并存的混合原因待复核状态"] Outcome.competingCauses
attribute [legal_auxiliary "关键事实待核的保守状态"] Outcome.pending
attribute [legal_auxiliary "承担赔偿责任及可选赔偿额（分）的裁断状态"] Outcome.liable

@[legal_model] def scope (x : Claim) : FactStatus :=
  FactStatus.all [x.railwayCarrier, x.goodsParcelOrBaggage, x.acceptanceThroughDelivery,
    x.lossShortageDeteriorationContaminationOrDamage]

@[legal_model] def assess (x : Claim) : Outcome :=
  let f := x.intentCaused.or x.grossNegligenceCaused
  match scope x, exemption x.causes, f with
  | .negated, _, _ => .outside
  | .established, .negated, _ => .liable (amount x.lossFen f x.mode)
  | .established, .established, .negated => .exempt
  | .established, .established, .established => .competingCauses
  | _, _, _ => .pending

@[legal_model] def assessmentReading : LegalModel (Claim → Outcome) :=
  ⟨{ source := art17
     methods := [.literal, .systematic]
     supporting := [⟨art18, .relatedProvision, "归因于免责事由时排除相应赔偿责任。"⟩,
       ⟨interpretation3, .authoritativeInterpretation, "保价运输的解限事由。"⟩]
     conclusion := "在承运范围内且排除各免责原因时承担责任，另依保价状态和过错因果核算。"
     scopeNote := "免责原因与故意或重大过失同时致损时转交复核，不裁断因果比例或优先关系。"
     assumptions := ["按可单独归因的损失核算，其他未分清的混合原因保留未定。"]
     externalFacts := ["企业、标的、承运期间、损失种类与金额、因果关系、保价与限额须另核。"] }, assess⟩

theorem scope_iff (x : Claim) :
    scope x = .established ↔ x.railwayCarrier = .established ∧
      x.goodsParcelOrBaggage = .established ∧ x.acceptanceThroughDelivery = .established ∧
      x.lossShortageDeteriorationContaminationOrDamage = .established := by
  simp [scope, FactStatus.all, FactStatus.and_eq_established_iff]

theorem liable_iff (x : Claim) (n : Option Nat) :
    assess x = .liable n ↔ scope x = .established ∧ exemption x.causes = .negated ∧
      amount x.lossFen (x.intentCaused.or x.grossNegligenceCaused) x.mode = n := by
  unfold assess
  cases scope x <;> cases exemption x.causes <;>
    cases x.intentCaused.or x.grossNegligenceCaused <;> simp

theorem exempt_iff (x : Claim) :
    assess x = .exempt ↔ scope x = .established ∧ exemption x.causes = .established ∧
      x.intentCaused = .negated ∧ x.grossNegligenceCaused = .negated := by
  rw [← FactStatus.or_eq_negated_iff]
  unfold assess
  cases scope x <;> cases exemption x.causes <;>
    cases x.intentCaused.or x.grossNegligenceCaused <;> simp

theorem competing_iff (x : Claim) :
    assess x = .competingCauses ↔ scope x = .established ∧ exemption x.causes = .established ∧
      (x.intentCaused = .established ∨ x.grossNegligenceCaused = .established) := by
  rw [← or_established]
  unfold assess
  cases scope x <;> cases exemption x.causes <;>
    cases x.intentCaused.or x.grossNegligenceCaused <;> simp

/-- 100分是假设上限。检验零、低一分、等额、高一分及缺证。 -/
theorem amount_edges :
    amount 0 .negated (.ordinary (some 100)) = some 0 ∧
    amount 99 .negated (.declared (some 100)) = some 99 ∧
    amount 100 .negated (.declared (some 100)) = some 100 ∧
    amount 101 .negated (.declared (some 100)) = some 100 ∧
    amount 101 .established (.declared (some 100)) = some 101 ∧
    amount 101 .negated (.ordinary (some 100)) = some 100 ∧
    amount 101 .established (.ordinary none) = some 101 ∧
    amount 1 .negated (.ordinary (some 0)) = some 0 ∧
    amount 1 .negated (.ordinary none) = none := by decide

theorem claim_edges :
    let c : Causes := ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩
    let x : Claim := ⟨.established, .established, .established, .established, c,
      .negated, .negated, .declared (some 100), 101⟩
    let y := { x with causes := { c with consigneeFault := .established } }
    assess x = .liable (some 100) ∧
    assess { x with grossNegligenceCaused := .established } = .liable (some 101) ∧
    assess { x with acceptanceThroughDelivery := .negated } = .outside ∧
    assess { x with causes := { c with consigneeFault := .undetermined } } = .pending ∧
    assess y = .exempt ∧
    assess { y with intentCaused := .established } = .competingCauses := by decide

/-! ## 逐条原文—规则机器核验投影 -/

@[legal_model, legal_non_action] inductive LossCompensationClause where
  | art17p1CarrierLiability
  | art17p1Item1Declared
  | art17p1Item2Ordinary
  | art17p1Item1OnPara1
  | art17p1Item2OnPara1
  | art17p2VoluntaryInsurance
  | art17p2InsurerLiability
  | art17p3Choice
  | art17p3NoCoercion
  | art18p1ExemptionIntro
  | art18p1Item1ForceMajeure
  | art18p1Item2InherentNature
  | art18p1Item3UserFault
  deriving DecidableEq, Repr

@[legal_model] def art17p1IntroModel : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 17 "1"
    "铁路运输企业应当对承运的货物、包裹、行李自接受承运时起到交付时止发生的灭失、短少、变质、污染或者损坏，承担赔偿责任：").literalModel
    "铁路运输企业对承运期间发生的灭失、短少、变质、污染或者损坏承担赔偿责任。"
    "仅核对第 17 条第 1 款统领句。"
    [.art17p1CarrierLiability]
@[legal_model] def art17p1IntroMap : LegalModel.EnumerationMapping art17p1IntroModel :=
  art17p1IntroModel.mapSingleExplicit "铁路运输企业应当对承运的货物、包裹、行李自接受承运时起到交付时止发生的灭失、短少、变质、污染或者损坏，承担赔偿责任："
  [.art17p1CarrierLiability]
@[norm_projection] def art17p1IntroProjection : LegalModel.EnumerationProjection art17p1IntroModel :=
  art17p1IntroMap.statement .duty "铁路运输企业"
    (decode := art17p1IntroMap.decodeExact
      "对承运的货物、包裹、行李自接受承运时起到交付时止发生的灭失、短少、变质、污染或者损坏，承担赔偿责任"
      "铁路运输企业应当对承运的货物、包裹、行李自接受承运时起到交付时止发生的灭失、短少、变质、污染或者损坏，承担赔偿责任：")
    (prerequisites := ["货物、包裹、行李发生灭失、短少、变质、污染或者损坏"])
    (proceduralTiming := some "自接受承运时起到交付时止")

@[legal_model] def art17p1I1Model : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 17 "1.1"
    "（一）托运人或者旅客根据自愿申请办理保价运输的，按照实际损失赔偿，但最高不超过保价额。").literalModel
    "办理保价运输的，按实际损失赔偿，最高不超过保价额。"
    "仅核对第 17 条第 1 款第 1 项。"
    [.art17p1Item1Declared]
@[legal_model] def art17p1I1Map : LegalModel.EnumerationMapping art17p1I1Model :=
  art17p1I1Model.mapSingleExplicit "（一）托运人或者旅客根据自愿申请办理保价运输的，按照实际损失赔偿，但最高不超过保价额。" [.art17p1Item1Declared]
@[norm_projection] def art17p1I1Projection : LegalModel.EnumerationProjection art17p1I1Model :=
  art17p1I1Map.statement .duty "铁路运输企业"
    (decode := art17p1I1Map.decodeExact
      "按照实际损失赔偿，但最高不超过保价额"
      "（一）托运人或者旅客根据自愿申请办理保价运输的，按照实际损失赔偿，但最高不超过保价额。")
    (prerequisites := ["托运人或者旅客根据自愿申请办理保价运输"])
    (quantityConstraint := some "最高不超过保价额")

@[legal_model] def art17p1I2Model : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 17 "1.2"
    "（二）未按保价运输承运的，按照实际损失赔偿，但最高不超过国务院铁路主管部门规定的赔偿限额；如果损失是由于铁路运输企业的故意或者重大过失造成的，不适用赔偿限额的规定，按照实际损失赔偿。").literalModel
    "未按保价运输承运的，按实际损失赔偿但最高不超过赔偿限额，因故意或重大过失致损的不受限额限制。"
    "仅核对第 17 条第 1 款第 2 项。"
    [.art17p1Item2Ordinary]
@[legal_model] def art17p1I2Map : LegalModel.EnumerationMapping art17p1I2Model :=
  art17p1I2Model.mapSingleExplicit "（二）未按保价运输承运的，按照实际损失赔偿，但最高不超过国务院铁路主管部门规定的赔偿限额；如果损失是由于铁路运输企业的故意或者重大过失造成的，不适用赔偿限额的规定，按照实际损失赔偿。"
  [.art17p1Item2Ordinary]
@[norm_projection] def art17p1I2Projection : LegalModel.EnumerationProjection art17p1I2Model :=
  art17p1I2Map.statement .duty "铁路运输企业"
    (decode := art17p1I2Map.decodeExact
      "按照实际损失赔偿，但最高不超过国务院铁路主管部门规定的赔偿限额"
      "（二）未按保价运输承运的，按照实际损失赔偿，但最高不超过国务院铁路主管部门规定的赔偿限额；如果损失是由于铁路运输企业的故意或者重大过失造成的，不适用赔偿限额的规定，按照实际损失赔偿。")
    (prerequisites := ["未按保价运输承运"])
    (exceptions := ["损失是由于铁路运输企业的故意或者重大过失造成的，不适用赔偿限额的规定，按照实际损失赔偿"])
    (quantityConstraint := some "最高不超过国务院铁路主管部门规定的赔偿限额")

@[legal_model] def art17p1ItemsModel : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 17 "1"
    "（一）托运人或者旅客根据自愿申请办理保价运输的，按照实际损失赔偿，但最高不超过保价额。\n（二）未按保价运输承运的，按照实际损失赔偿，但最高不超过国务院铁路主管部门规定的赔偿限额；如果损失是由于铁路运输企业的故意或者重大过失造成的，不适用赔偿限额的规定，按照实际损失赔偿。").literalModel
    "第 17 条第 1 款两项赔偿标准在整款法源上的全量原文映射。"
    "配合整款法源 `art17` 覆盖两项分句。"
    [.art17p1Item1OnPara1, .art17p1Item2OnPara1]
@[legal_model] def art17p1ItemsMap : LegalModel.EnumerationMapping art17p1ItemsModel :=
  art17p1ItemsModel.mapAtoms [
    ("（一）托运人或者旅客根据自愿申请办理保价运输的，按照实际损失赔偿，但最高不超过保价额。", .art17p1Item1OnPara1),
    ("（二）未按保价运输承运的，按照实际损失赔偿，但最高不超过国务院铁路主管部门规定的赔偿限额；如果损失是由于铁路运输企业的故意或者重大过失造成的，不适用赔偿限额的规定，按照实际损失赔偿。", .art17p1Item2OnPara1)]

@[legal_model] def art17p2S1Model : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 17 "2"
    "托运人或者旅客根据自愿可以向保险公司办理货物运输保险，").literalModel
    "托运人或者旅客根据自愿可以向保险公司办理货物运输保险。"
    "仅核对第 17 条第 2 款前段。"
    [.art17p2VoluntaryInsurance]
@[legal_model] def art17p2S1Map : LegalModel.EnumerationMapping art17p2S1Model :=
  art17p2S1Model.mapSingleExplicit "托运人或者旅客根据自愿可以向保险公司办理货物运输保险" [.art17p2VoluntaryInsurance]
@[norm_projection] def art17p2S1Projection : LegalModel.EnumerationProjection art17p2S1Model :=
  art17p2S1Map.statement .permission "托运人或者旅客"
    (decode := art17p2S1Map.decodeExact
      "根据自愿向保险公司办理货物运输保险"
      "托运人或者旅客根据自愿可以向保险公司办理货物运输保险")

@[legal_model] def art17p2S2Model : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 17 "2"
    "保险公司按照保险合同的约定承担赔偿责任。").literalModel
    "保险公司按照保险合同的约定承担赔偿责任。"
    "仅核对第 17 条第 2 款后段。"
    [.art17p2InsurerLiability]
@[legal_model] def art17p2S2Map : LegalModel.EnumerationMapping art17p2S2Model :=
  art17p2S2Model.mapSingleExplicit "保险公司按照保险合同的约定承担赔偿责任" [.art17p2InsurerLiability]
@[norm_projection] def art17p2S2Projection : LegalModel.EnumerationProjection art17p2S2Model :=
  art17p2S2Map.statement .duty "保险公司"
    (decode := art17p2S2Map.decodeExact
      "按照保险合同的约定承担赔偿责任"
      "保险公司按照保险合同的约定承担赔偿责任")

@[legal_model] def art17p3S1Model : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 17 "3"
    "托运人或者旅客根据自愿，可以办理保价运输，也可以办理货物运输保险；还可以既不办理保价运输，也不办理货物运输保险。").literalModel
    "托运人或旅客可自愿选择办理保价运输、货物运输保险或均不办理。"
    "仅核对第 17 条第 3 款第 1 句。"
    [.art17p3Choice]
@[legal_model] def art17p3S1Map : LegalModel.EnumerationMapping art17p3S1Model :=
  art17p3S1Model.mapSingleExplicit "托运人或者旅客根据自愿，可以办理保价运输，也可以办理货物运输保险；还可以既不办理保价运输，也不办理货物运输保险" [.art17p3Choice]
@[norm_projection] def art17p3S1Projection : LegalModel.EnumerationProjection art17p3S1Model :=
  art17p3S1Map.statement .permission "托运人或者旅客"
    (decode := art17p3S1Map.decodeExact
      "办理保价运输，也可以办理货物运输保险；还可以既不办理保价运输，也不办理货物运输保险"
      "托运人或者旅客根据自愿，可以办理保价运输，也可以办理货物运输保险；还可以既不办理保价运输，也不办理货物运输保险")

@[legal_model] def art17p3S2Model : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 17 "3"
    "不得以任何方式强迫办理保价运输或者货物运输保险。").literalModel
    "不得以任何方式强迫办理保价运输或者货物运输保险。"
    "仅核对第 17 条第 3 款第 2 句。"
    [.art17p3NoCoercion]
@[legal_model] def art17p3S2Map : LegalModel.EnumerationMapping art17p3S2Model :=
  art17p3S2Model.mapSingleExplicit "不得以任何方式强迫办理保价运输或者货物运输保险" [.art17p3NoCoercion]
@[norm_projection] def art17p3S2Projection : LegalModel.EnumerationProjection art17p3S2Model :=
  art17p3S2Map.statement .prohibition "任何单位或个人"
    (decode := art17p3S2Map.decodeExact
      "以任何方式强迫办理保价运输或者货物运输保险"
      "不得以任何方式强迫办理保价运输或者货物运输保险")

@[legal_model] def art18p1IntroModel : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 18 "1"
    "由于下列原因造成的货物、包裹、行李损失的，铁路运输企业不承担赔偿责任：").literalModel
    "由于法定三项免责原因造成损失的，铁路运输企业不承担赔偿责任。"
    "仅核对第 18 条第 1 款统领句。"
    [.art18p1ExemptionIntro]
@[legal_model] def art18p1IntroMap : LegalModel.EnumerationMapping art18p1IntroModel :=
  art18p1IntroModel.mapSingleExplicit "由于下列原因造成的货物、包裹、行李损失的，铁路运输企业不承担赔偿责任：" [.art18p1ExemptionIntro]
@[norm_projection] def art18p1IntroProjection : LegalModel.EnumerationProjection art18p1IntroModel :=
  art18p1IntroMap.statement .exemption "铁路运输企业"
    (decode := art18p1IntroMap.decodeExact
      "不承担赔偿责任"
      "由于下列原因造成的货物、包裹、行李损失的，铁路运输企业不承担赔偿责任：")
    (prerequisites := ["货物、包裹、行李损失是由于不可抗力、物品本身自然属性或合理损耗、托运人、收货人或者旅客的过错造成的"])

@[legal_model] def art18p1ItemsModel : LegalModel (List LossCompensationClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_009", "2015-04-24"⟩ 18 "1"
    "（一）不可抗力。\n（二）货物或者包裹、行李中的物品本身的自然属性，或者合理损耗。\n（三）托运人、收货人或者旅客的过错。").literalModel
    "第 18 条第 1 款列举的三项铁路运输企业免责原因。"
    "覆盖第 18 条第 1 款全部三项子目原文。"
    [.art18p1Item1ForceMajeure, .art18p1Item2InherentNature, .art18p1Item3UserFault]
@[legal_model] def art18p1ItemsMap : LegalModel.EnumerationMapping art18p1ItemsModel :=
  art18p1ItemsModel.mapAtoms [
    ("（一）不可抗力。", .art18p1Item1ForceMajeure),
    ("（二）货物或者包裹、行李中的物品本身的自然属性，或者合理损耗。", .art18p1Item2InherentNature),
    ("（三）托运人、收货人或者旅客的过错。", .art18p1Item3UserFault)]

end CnLaw.Semantics.Economic.Railway.LossCompensation
