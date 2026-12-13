import CnLaw.Kernel.LegalModel.Attributes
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
  provision := ⟨.registered "cn_05_009", "2015-04-24", ⟨17, 0⟩, "1"⟩
  quotation := "铁路运输企业应当对承运的货物、包裹、行李自接受承运时起到交付时止发生的灭失、短少、变质、污染或者损坏，承担赔偿责任：（一）托运人或者旅客根据自愿申请办理保价运输的，按照实际损失赔偿，但最高不超过保价额。（二）未按保价运输承运的，按照实际损失赔偿，但最高不超过国务院铁路主管部门规定的赔偿限额；如果损失是由于铁路运输企业的故意或者重大过失造成的，不适用赔偿限额的规定，按照实际损失赔偿。"

/-- 保价须已核定自愿申请办理；未保价时输入依法核定的主管部门限额。 -/
@[legal_model] inductive Carriage where
  | declared (valueFen : Option Nat)
  | ordinary (limitFen : Option Nat)
  | unresolved
  deriving DecidableEq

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
    "2020-12-23", ⟨3, 0⟩, "2"⟩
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
  provision := ⟨.registered "cn_05_009", "2015-04-24", ⟨18, 0⟩, "1"⟩
  quotation := "由于下列原因造成的货物、包裹、行李损失的，铁路运输企业不承担赔偿责任：（一）不可抗力。（二）货物或者包裹、行李中的物品本身的自然属性，或者合理损耗。（三）托运人、收货人或者旅客的过错。"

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

@[legal_model] inductive Outcome where
  | outside | exempt | competingCauses | pending
  | liable (amountFen : Option Nat)
  deriving DecidableEq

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

end CnLaw.Semantics.Economic.Railway.LossCompensation
