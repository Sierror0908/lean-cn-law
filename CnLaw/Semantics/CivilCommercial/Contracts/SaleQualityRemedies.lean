import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import Init.Omega

/-!
# 买卖合同质量争议中的四类请求

《最高人民法院关于审理买卖合同纠纷案件适用法律问题的解释》第15、16、17、24条。
2020年12月23日修正，修正文本自2021年1月1日起施行。个案时间效力另核。
原文见 corpus/sale_contract_interp.md。第17条转引《民法典》第582条。

逐项检查特定请求的支持或不支持事由。同一瑕疵可能涉及多项请求，
不在此决定请求权竞合、是否属于第24条所指的瑕疵担保责任或最终给付额。
成立、否定、未定均指该项法定事由。否定一项事由不能反推出相反裁判。
-/

namespace CnLaw.Semantics.SaleQualityRemedies

open CnLaw CnLaw.Organization

/-! ## 第15条 出卖人请求支付质保金 -/

/-- 分别核实未及时解决与价值、使用效果之间的因果。第三方独立致损不计入。 -/
@[legal_model] structure Retention where
  retainedByAgreement : FactStatus
  unresolvedInWarranty : FactStatus
  /-- 保证期内未及时解决该质量问题所致的价值影响。仅有影响而因果未明时取未定。 -/
  valueAffectedByDelay : FactStatus
  /-- 保证期内未及时解决该质量问题所致的使用效果影响。仅有影响而因果未明时取未定。 -/
  useAffectedByDelay : FactStatus
  sellerClaimsBalance : FactStatus

@[legal_model] def withhold : LegalModel (Retention → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "sale_contract_interp",
                   "2020-12-23", .ordinary 15, "1"⟩
                 quotation := "买受人依约保留部分价款作为质量保证金，出卖人在质量保证期未及时解决质量问题而影响标的物的价值或者使用效果，出卖人主张支付该部分价款的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "依约留存且保证期内未及时解决质量问题，因而影响价值或使用效果之一时，不支持出卖人对该部分的付款请求。"
     scopeNote := "只审查作为质保金留存的价款，不推论其余价款的到期或免除。"
     externalFacts := ["留存依据、保证期内处理的及时性、两种影响与迟延处理的因果联系、请求范围。"] },
   fun r => r.retainedByAgreement.and (r.unresolvedInWarranty.and
     ((r.valueAffectedByDelay.or r.useAffectedByDelay).and r.sellerClaimsBalance))⟩

theorem withhold_iff (r : Retention) :
    withhold.expected r = .established ↔
      r.retainedByAgreement = .established ∧ r.unresolvedInWarranty = .established ∧
      (r.valueAffectedByDelay = .established ∨ r.useAffectedByDelay = .established) ∧
      r.sellerClaimsBalance = .established := by
  simp only [withhold, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem withhold_negated_iff (r : Retention) :
    withhold.expected r = .negated ↔
      r.retainedByAgreement = .negated ∨ r.unresolvedInWarranty = .negated ∨
      (r.valueAffectedByDelay = .negated ∧ r.useAffectedByDelay = .negated) ∨
      r.sellerClaimsBalance = .negated := by
  simp only [withhold, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 价值虽下降但已查明由第三方独立造成时，只有迟延所致的使用效果影响能满足本项。
若使用效果没有受影响、价值下降的原因不明，也不能径行拒付。 -/
theorem unrelated_value_loss (useCause : FactStatus) :
    withhold.expected ⟨.established, .established, .negated, useCause, .established⟩ = useCause ∧
    withhold.expected ⟨.established, .established, .undetermined, .negated, .established⟩ =
      .undetermined := by
  cases useCause <;> decide

/-! ## 第16条 买受人请求负担修理费用 -/

/-- 以同一次修理费用请求为单位。异议是否落在适用期间由外部核定，
不把检验期、质保期、合理期限相加或一律取最长。修理可含自行修理和委托修理两部分。 -/
@[legal_model] structure Repair where
  timelyQualityObjection : FactStatus
  sellerFailedAsRequested : FactStatus
  emergency : FactStatus
  repairedByBuyer : FactStatus
  repairedViaThirdParty : FactStatus
  costsCausedByRepair : FactStatus
  costsReasonable : FactStatus
  buyerClaimsCosts : FactStatus

@[legal_model] def repairCosts : LegalModel (Repair → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "sale_contract_interp",
                   "2020-12-23", .ordinary 16, "1"⟩
                 quotation := "买受人在检验期限、质量保证期、合理期限内提出质量异议，出卖人未按要求予以修理或者因情况紧急，买受人自行或者通过第三人修理标的物后，主张出卖人负担因此发生的合理费用的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "情况紧急可独立满足修理事由。仍须在适用期限内提出质量异议、实际修理并请求负担由此发生的合理费用。"
     scopeNote := "仅核验本条所列期间内提出异议的路径。通知期限限制的排除及其后果另核，不从期限外直接推出败诉。"
     externalFacts := ["适用期间及异议、修理要求与响应、紧急性、修理实施、费用来源与合理性、修理后提出的请求。"] },
   fun r => r.timelyQualityObjection.and ((r.sellerFailedAsRequested.or r.emergency).and
     ((r.repairedByBuyer.or r.repairedViaThirdParty).and
       (r.costsCausedByRepair.and (r.costsReasonable.and r.buyerClaimsCosts))))⟩

theorem repair_costs_iff (r : Repair) :
    repairCosts.expected r = .established ↔
      r.timelyQualityObjection = .established ∧
      (r.sellerFailedAsRequested = .established ∨ r.emergency = .established) ∧
      (r.repairedByBuyer = .established ∨ r.repairedViaThirdParty = .established) ∧
      r.costsCausedByRepair = .established ∧ r.costsReasonable = .established ∧
      r.buyerClaimsCosts = .established := by
  simp only [repairCosts, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem repair_costs_negated_iff (r : Repair) :
    repairCosts.expected r = .negated ↔
      r.timelyQualityObjection = .negated ∨
      (r.sellerFailedAsRequested = .negated ∧ r.emergency = .negated) ∨
      (r.repairedByBuyer = .negated ∧ r.repairedViaThirdParty = .negated) ∨
      r.costsCausedByRepair = .negated ∨ r.costsReasonable = .negated ∨
      r.buyerClaimsCosts = .negated := by
  simp only [repairCosts, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 紧急委托第三人修理，其他要件已核实。无论卖方回应如何，异议事实仍独立起作用。 -/
theorem emergency_preserves_objection (notice response : FactStatus) :
    repairCosts.expected ⟨notice, response, .established, .negated, .established,
      .established, .established, .established⟩ = notice := by
  cases notice <;> cases response <;> decide

/-! ## 第17条 减价、差价计算及返还 -/

/-- 第582条的约定、补充确定和合理选择条件依法另核。第二项专指当事人主张的交付时市场差价算法。 -/
@[legal_model] def reduction : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "sale_contract_interp",
                   "2020-12-23", .ordinary 17, "1"⟩
                 quotation := "标的物质量不符合约定，买受人依照民法典第五百八十二条的规定要求减少价款的，人民法院应予支持。当事人主张以符合约定的标的物和实际交付的标的物按交付时的市场价值计算差价的，人民法院应予支持。" }
     methods := [.literal, .systematic]
     conclusion := "质量不符且买受人依第582条请求减价时支持减价。支持按交付时市场差价计算还须当事人提出该主张。"
     scopeNote := "只核验本条减价请求及其计算方法，不以当事人未主张特定算法否定减价事由。"
     supporting := [{ source := { provision := ⟨.registered "cn_03_001",
                                    "2020-05-28", .ordinary 582, "1"⟩
                                  quotation := "履行不符合约定的，应当按照当事人的约定承担违约责任。对违约责任没有约定或者约定不明确，依据本法第五百一十条的规定仍不能确定的，受损害方根据标的的性质以及损失的大小，可以合理选择请求对方承担修理、重作、更换、退货、减少价款或者报酬等违约责任。" }
                      role := .relatedProvision
                      scopeNote := "核对请求是否符合约定或依法合理选择减价的条件。" }]
     externalFacts := ["质量不符、依照第582条提出减价请求、当事人是否主张该差价算法。"] },
   fun defect request method =>
     let ground := defect.and request
     (ground, ground.and method)⟩

theorem reduction_iff (d r m : FactStatus) :
    ((reduction.expected d r m).1 = .established ↔ d = .established ∧ r = .established) ∧
    ((reduction.expected d r m).1 = .negated ↔ d = .negated ∨ r = .negated) ∧
    ((reduction.expected d r m).2 = .established ↔
      (d = .established ∧ r = .established) ∧ m = .established) ∧
    ((reduction.expected d r m).2 = .negated ↔
      (d = .negated ∨ r = .negated) ∨ m = .negated) := by
  simp only [reduction, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

theorem reduction_without_method :
    reduction.expected .established .established .negated = (.established, .negated) := by
  decide

/-- 同一交付时点的两个市场价值，单位分。保留有符号差额，不把负数解释成买受人应补价。 -/
@[legal_model] def marketGapFen : LegalModel (Nat → Nat → Int) :=
  ⟨{ source := reduction.reading.source
     methods := [.literal]
     conclusion := "用符合约定时的市场价值减去实交标的物市场价值，区分正差额、等值与倒挂。"
     scopeNote := "仅计算已核定估值之差，不能代替减价后的应付价款或直接当作应退额。"
     externalFacts := ["交付时符合约定与实际交付两种状态下的市场价值，均以分计。"] },
   fun conformingFen deliveredFen => (conformingFen : Int) - deliveredFen⟩

theorem gap_exact (conformingFen deliveredFen : Nat) :
    marketGapFen.expected conformingFen deliveredFen + deliveredFen = (conformingFen : Int) := by
  simp [marketGapFen]

/-- 减价后返还请求。已付额、减价后应付额以分计，零支付可排除超付，其余缺额待核。
第一项只查返还事由，第二项为账面超付额，不因未请求而抹掉超付。 -/
@[legal_model] def refund : LegalModel
    (FactStatus → Option Nat → Option Nat → FactStatus × Option Nat) :=
  ⟨{ source := { provision := ⟨.registered "sale_contract_interp",
                   "2020-12-23", .ordinary 17, "2"⟩
                 quotation := "价款已经支付，买受人主张返还减价后多出部分价款的，人民法院应予支持。" }
     methods := [.literal, .systematic]
     conclusion := "已核定减价后，买受人请求返还的对象仅为实际支付超过减价后应付价款的部分。"
     scopeNote := "不裁判减价是否成立。部分支付时只作账目比较，不预设何时应支付余额。"
     supporting := [{ source := reduction.reading.source, role := .relatedProvision
                      scopeNote := "先核定减价后的应付价款，不把市场差价当作已付价款。" }]
     externalFacts := ["买受人请求返还多付部分、实际支付额和核定的减价后应付额。"] },
   fun claim paidFen dueFen =>
     match paidFen, dueFen with
     | some paid, some due => (claim.and (.ofBool (due < paid)), some (paid - due))
     | some 0, none => (.negated, some 0)
     | _, _ => (claim.and .undetermined, none)⟩

theorem zero_paid (claim : FactStatus) (dueFen : Option Nat) :
    refund.expected claim (some 0) dueFen = (.negated, some 0) := by
  cases dueFen <;> cases claim <;> simp [refund, FactStatus.ofBool, FactStatus.and]

theorem refund_missing (claim : FactStatus) (paidFen dueFen : Option Nat)
    (h : paidFen = none ∨ (paidFen ≠ some 0 ∧ dueFen = none)) :
    refund.expected claim paidFen dueFen =
      (if claim = .negated then .negated else .undetermined, none) := by
  rcases h with rfl | ⟨h, rfl⟩
  · cases claim <;> cases dueFen <;> rfl
  · cases paidFen with
    | none => cases claim <;> rfl
    | some paid => cases paid <;> cases claim <;> simp_all [refund, FactStatus.and]

theorem refund_amount_missing_iff (claim : FactStatus) (paidFen dueFen : Option Nat) :
    (refund.expected claim paidFen dueFen).2 = none ↔
      paidFen = none ∨ (paidFen ≠ some 0 ∧ dueFen = none) := by
  cases paidFen with
  | none => cases dueFen <;> simp [refund]
  | some paid => cases paid <;> cases dueFen <;> simp [refund]

theorem refund_no_excess (claim : FactStatus) (paidFen dueFen : Nat) (h : paidFen ≤ dueFen) :
    refund.expected claim (some paidFen) (some dueFen) = (.negated, some 0) := by
  simp [refund, Nat.not_lt.mpr h, FactStatus.ofBool, FactStatus.and_negated, Nat.sub_eq_zero_of_le h]

/-- 包括只多付一分。多付额加应付额恰等于已付额。 -/
theorem refund_positive (claim : FactStatus) (dueFen extraFen : Nat) :
    refund.expected claim (some (dueFen + extraFen + 1)) (some dueFen) =
      (claim, some (extraFen + 1)) := by
  simp [refund, FactStatus.ofBool, FactStatus.and_established, Nat.add_assoc]

theorem refund_one_fen (dueFen : Nat) :
    refund.expected .established (some (dueFen + 1)) (some dueFen) = (.established, some 1) :=
  refund_positive .established dueFen 0

/-! ## 第24条 对缔约时已知瑕疵的抗辩 -/

/-- 前两项是知道、应当知道瑕疵。例外另问该瑕疵会否显著降低基本效用，
以及买受人缔约时对此后果的实际认知。 -/
@[legal_model] def warrantyBar : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "sale_contract_interp",
                   "2020-12-23", .ordinary 24, "1"⟩
                 quotation := "买受人在缔约时知道或者应当知道标的物质量存在瑕疵，主张出卖人承担瑕疵担保责任的，人民法院不予支持，但买受人在缔约时不知道该瑕疵会导致标的物的基本效用显著降低的除外。" }
     methods := [.literal]
     conclusion := "缔约时知道或应知瑕疵可触发不支持事由。瑕疵会显著降低基本效用且买受人当时不知道这一后果时排除该事由。"
     scopeNote := "只查针对同一瑕疵的担保责任请求。排除本事由不等于请求当然获支持。"
     externalFacts := ["缔约时知情与应知、基本效用所受影响及当时对该后果的实际认识、买受人的请求。"] },
   fun knew ought significant knewEffect claim =>
     claim.and ((knew.or ought).and (significant.and knewEffect.not).not)⟩

theorem warranty_bar_iff (k o s e c : FactStatus) :
    warrantyBar.expected k o s e c = .established ↔
      c = .established ∧ (k = .established ∨ o = .established) ∧
      (s = .negated ∨ e = .established) := by
  simp only [warrantyBar, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem warranty_bar_negated_iff (k o s e c : FactStatus) :
    warrantyBar.expected k o s e c = .negated ↔
      c = .negated ∨ (k = .negated ∧ o = .negated) ∨
      (s = .established ∧ e = .negated) := by
  simp only [warrantyBar, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem unknown_effect (ought : FactStatus) :
    warrantyBar.expected .established ought .established .negated .established = .negated ∧
    warrantyBar.expected .established ought .established .undetermined .established = .undetermined ∧
    warrantyBar.expected .established ought .established .established .established = .established := by
  cases ought <;> decide

/-- 防止相邻条款错接，特别是将第17条两款互换或误引其他减价依据。 -/
theorem provision_locations :
    [withhold.provision, repairCosts.provision, reduction.provision,
      marketGapFen.provision, refund.provision, warrantyBar.provision].map
        (fun p => (p.article, p.paragraph)) =
      [(.ordinary 15, "1"), (.ordinary 16, "1"), (.ordinary 17, "1"),
       (.ordinary 17, "1"), (.ordinary 17, "2"), (.ordinary 24, "1")] ∧
    reduction.supporting.map (fun s => s.provision) =
      [⟨.registered "cn_03_001", "2020-05-28", .ordinary 582, "1"⟩] := by
  decide

end CnLaw.Semantics.SaleQualityRemedies
