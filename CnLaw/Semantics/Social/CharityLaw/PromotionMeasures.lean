import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Social.Charity.Fundraising
import CnLaw.Semantics.Social.CharityLaw.GeneralScope

/-!
# 《中华人民共和国慈善法》促进措施全章语义模型

法源：`cn_06_024`（2023-12-29 修正，2024-09-05 施行），复用
`CnLaw.Semantics.CharityFundraising.family`，完整覆盖第十章促进措施（第 83–102 条）。

核心建模与证明亮点：
1. **发展规划、信息共享与税收优惠体系**（第 83–86、88–90 条）：
   明确慈善信托享受第 88 条税收优惠受第 45 条第 2 款七日备案门禁约束，政府有关部门对依法享受
   税收优惠者负有及时办理手续义务；
2. **企业慈善捐赠超限额部分三年结转扣除精确整数算术模型**（第 87 条）：
   以人民币分为单位精确刻画第 87 条第 1 款企业所得税公益捐赠超限额部分按顺序结转以后三个纳税年度
   （`y+1, y+2, y+3`）并在第 4 年届满失效的精确余额守恒公式（`used1 + used2 + used3 + expired = excess`），
   同步建模第 87 条第 2 款境外慈善捐赠物资关税与进口环节增值税减免；
3. **非货币财产过户费免征与直接捐赠排除、特殊优惠三领域**（第 91–92 条）：
   精确枚举第 91 条四类权利转让免征行政事业性费用的财产（实物、有价证券、股权、知识产权）并证成
   须“向慈善组织捐赠”方可适用（直接向受益人捐赠不落入本条），枚举第 92 条三类特殊优惠领域；
4. **慈善服务设施用地严格限定第 3 条第（一）（二）项与禁止擅改用途**（第 93 条）：
   证成第 3 条第（三）至（六）项活动（含突发事件救助、科教文卫体、环保）不可依第 93 条申请国有
   划拨土地或农村集体建设用地，且获批用地非经法定程序不得改变用途；
5. **金融、政府购买服务、社区慈善、学校/媒体文化弘扬、冠名权、表彰信用与境外合作**（第 94–102 条）：
   证成第 99 条捐赠人冠名权须经受益人同意（且法定需批准的从其规定），以及第 102 条慈善组织接受境外
   捐赠或涉外合作须履行国家批准、备案程序。
-/

namespace CnLaw.Semantics.Social.CharityLaw.PromotionMeasures

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.CharityFundraising
open CnLaw.Semantics.Social.CharityLaw.GeneralScope

@[legal_auxiliary "三值逻辑否定等价引理"]
private theorem factStatus_not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取成立等价引理"]
private theorem factStatus_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定为否等价引理"]
private theorem factStatus_not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值逻辑析取为否等价引理"]
private theorem factStatus_or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第 83–90 条：规划共享与多主体税收优惠（含第 87 条三年结转精确核算） -/

/-- 第 83–84 条政府规划政策、需求信息服务及跨部门信息共享机制。 -/
@[legal_model] structure GovPromotionPlanningInput where
  includedInDevPlanAndPolicies : FactStatus
  deptsProvideDemandInfoAndGuidance : FactStatus
  mcaBuiltCrossDeptInfoSharing : FactStatus

@[legal_model] def govPlanningAndInfoSharing :
    LegalModel (GovPromotionPlanningInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 83 "1",
        "县级以上人民政府应当将慈善事业纳入国民经济和社会发展规划，制定促进慈善事业发展的政策和措施。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 83 "2",
         "县级以上人民政府有关部门应当在各自职责范围内，向慈善组织、慈善信托受托人等提供慈善需求信息，为慈善活动提供指导和帮助。"⟩,
        .relatedProvision, "第83条第2款有关部门提供需求信息与指导。"⟩,
       ⟨⟨.fromFamily family .v2023 84 "1",
         "县级以上人民政府民政部门应当建立与其他部门之间的慈善信息共享机制。"⟩,
        .relatedProvision, "第84条跨部门慈善信息共享机制。"⟩]
     methods := [.literal]
     conclusion := "县级以上人民政府、有关部门及民政部门分别承担规划政策制定、需求信息服务及跨部门信息共享三项促进职责。"
     scopeNote := "仅核验县级以上层级职责履行。"
     externalFacts := ["是否纳入规划并制定政策、是否提供需求信息与指导、是否建立部门间信息共享机制。"] },
   fun x => FactStatus.all [x.includedInDevPlanAndPolicies,
     x.deptsProvideDemandInfoAndGuidance, x.mcaBuiltCrossDeptInfoSharing]⟩

theorem art84_cross_dept_info_sharing_required (p d : FactStatus) :
    govPlanningAndInfoSharing.expected ⟨p, d, .negated⟩ = .negated := by
  cases p <;> cases d <;> decide

theorem gov_planning_sharing_iff (x : GovPromotionPlanningInput) :
    (govPlanningAndInfoSharing.expected x = .established ↔
      x.includedInDevPlanAndPolicies = .established ∧
      x.deptsProvideDemandInfoAndGuidance = .established ∧
      x.mcaBuiltCrossDeptInfoSharing = .established) ∧
    (govPlanningAndInfoSharing.expected x = .negated ↔
      x.includedInDevPlanAndPolicies = .negated ∨
      x.deptsProvideDemandInfoAndGuidance = .negated ∨
      x.mcaBuiltCrossDeptInfoSharing = .negated) := by
  constructor <;> simp [govPlanningAndInfoSharing, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第 85–86、88–90 条：慈善组织、慈善信托（受第 45 条备案制约）及受益人税收优惠与部门及时办理义务。 -/
@[legal_model] structure TaxPreferenceActorsInput where
  isCharityOrgLawful : FactStatus
  isCharityTrustLawful : FactStatus
  trustTimelyFiledPerArt45 : FactStatus
  isBeneficiaryReceivingCharityDonation : FactStatus
  deptProcessedTimely : FactStatus

@[legal_model] structure TaxPreferenceActorsOutcome where
  charityOrgEligible : FactStatus
  charityTrustEligible : FactStatus
  beneficiaryEligible : FactStatus
  timelyHandlingSatisfied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def taxPreferenceEligibility :
    LegalModel (TaxPreferenceActorsInput → TaxPreferenceActorsOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 85 "2",
        "国家对慈善事业实施税收优惠政策，具体办法由国务院财政、税务部门会同民政部门依照税收法律、行政法规的规定制定。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 85 "1",
         "国家鼓励、引导、支持有意愿有能力的自然人、法人和非法人组织积极参与慈善事业。"⟩,
        .relatedProvision, "第85条第1款鼓励参与。"⟩,
       ⟨⟨.fromFamily family .v2023 86 "1", "慈善组织及其取得的收入依法享受税收优惠。"⟩,
        .relatedProvision, "第86条慈善组织税收优惠。"⟩,
       ⟨⟨.fromFamily family .v2023 88 "1",
         "自然人、法人和非法人组织设立慈善信托开展慈善活动的，依法享受税收优惠。"⟩,
        .relatedProvision, "第88条慈善信托税收优惠。"⟩,
       ⟨⟨.fromFamily family .v2023 45 "2",
         "未按照前款规定将相关文件报民政部门备案的，不享受税收优惠。"⟩,
        .relatedProvision, "第45条第2款慈善信托备案与税收优惠联动门禁。"⟩,
       ⟨⟨.fromFamily family .v2023 89 "1", "受益人接受慈善捐赠，依法享受税收优惠。"⟩,
        .relatedProvision, "第89条受益人税收优惠。"⟩,
       ⟨⟨.fromFamily family .v2023 90 "1",
         "慈善组织、捐赠人、受益人依法享受税收优惠的，有关部门应当及时办理相关手续。"⟩,
        .relatedProvision, "第90条及时办理税收优惠手续。"⟩]
     methods := [.literal, .systematic]
     conclusion := "慈善组织与受益人依法享税收优惠，慈善信托另须满足第45条七日备案前提；凡任一主体依法享有税收优惠时，有关部门须及时办理手续。"
     scopeNote := "具体免税资格认定与税前扣除比例仍须依国务院财税部门会同民政部门制定的办法核定。"
     externalFacts := ["主体资格、慈善信托按期备案状态及有关部门办理时效。"] },
   fun x =>
     let trustOk := x.isCharityTrustLawful.and x.trustTimelyFiledPerArt45
     let anyEligible := x.isCharityOrgLawful.or (trustOk.or x.isBeneficiaryReceivingCharityDonation)
     ⟨x.isCharityOrgLawful, trustOk, x.isBeneficiaryReceivingCharityDonation,
      anyEligible.and x.deptProcessedTimely⟩⟩

theorem art85_unfiled_trust_does_not_trigger_tax_handling (p : FactStatus) :
    (taxPreferenceEligibility.expected ⟨.negated, .established, .negated, .negated, p⟩).timelyHandlingSatisfied = .negated := by
  cases p <;> decide

theorem art86_charity_org_tax_preference_iff (x : TaxPreferenceActorsInput) :
    ((taxPreferenceEligibility.expected x).charityOrgEligible = .established ↔
      x.isCharityOrgLawful = .established) ∧
    ((taxPreferenceEligibility.expected x).charityOrgEligible = .negated ↔
      x.isCharityOrgLawful = .negated) := ⟨Iff.rfl, Iff.rfl⟩

theorem art89_beneficiary_tax_preference_iff (x : TaxPreferenceActorsInput) :
    ((taxPreferenceEligibility.expected x).beneficiaryEligible = .established ↔
      x.isBeneficiaryReceivingCharityDonation = .established) ∧
    ((taxPreferenceEligibility.expected x).beneficiaryEligible = .negated ↔
      x.isBeneficiaryReceivingCharityDonation = .negated) := ⟨Iff.rfl, Iff.rfl⟩

theorem art90_timely_tax_procedure_iff (x : TaxPreferenceActorsInput) :
    ((taxPreferenceEligibility.expected x).timelyHandlingSatisfied = .established ↔
      (x.isCharityOrgLawful = .established ∨
       (x.isCharityTrustLawful = .established ∧ x.trustTimelyFiledPerArt45 = .established) ∨
       x.isBeneficiaryReceivingCharityDonation = .established) ∧
      x.deptProcessedTimely = .established) ∧
    ((taxPreferenceEligibility.expected x).timelyHandlingSatisfied = .negated ↔
      (x.isCharityOrgLawful = .negated ∧
       (x.isCharityTrustLawful = .negated ∨ x.trustTimelyFiledPerArt45 = .negated) ∧
       x.isBeneficiaryReceivingCharityDonation = .negated) ∨
      x.deptProcessedTimely = .negated) := by
  constructor <;> simp only [taxPreferenceEligibility,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    factStatus_or_established_iff, factStatus_or_negated_iff]

theorem trust_tax_preference_gated_by_art45 (x : TaxPreferenceActorsInput) :
    ((taxPreferenceEligibility.expected x).charityTrustEligible = .established ↔
      x.isCharityTrustLawful = .established ∧ x.trustTimelyFiledPerArt45 = .established) ∧
    ((taxPreferenceEligibility.expected x).charityTrustEligible = .negated ↔
      x.isCharityTrustLawful = .negated ∨ x.trustTimelyFiledPerArt45 = .negated) :=
  ⟨FactStatus.and_eq_established_iff x.isCharityTrustLawful x.trustTimelyFiledPerArt45,
   FactStatus.and_eq_negated_iff x.isCharityTrustLawful x.trustTimelyFiledPerArt45⟩

/-- 第 87 条第 1 款企业慈善捐赠超限额部分三年结转扣除精确模型（金额单位：人民币分）。
- 当年扣除上限 `cap0`，超出部分 `excess = donation - cap0`；
- 依次在后续三个纳税年度（`y+1, y+2, y+3`）的可用剩余扣除额度 `room1, room2, room3` 内结转扣除；
- 三个年度仍未扣完的剩余额 `expired` 在第 4 年届满失效（不再结转）。 -/
@[legal_model] structure EnterpriseCarryforwardInput where
  donationYear : Nat
  donationFen : Nat
  currentYearCapFen : Nat
  year1RoomFen : Nat
  year2RoomFen : Nat
  year3RoomFen : Nat

@[legal_model] structure EnterpriseCarryforwardResult where
  deductedYear0 : Nat
  initialExcess : Nat
  usedYear1 : Nat
  usedYear2 : Nat
  usedYear3 : Nat
  expiredAfterYear3 : Nat
  lastEligibleTaxYear : Nat
  deriving DecidableEq, Repr

@[legal_model] def enterpriseDonationCarryforward :
    LegalModel (EnterpriseCarryforwardInput → EnterpriseCarryforwardResult) :=
  ⟨{ source := ⟨.fromFamily family .v2023 87 "1",
        "自然人、法人和非法人组织捐赠财产用于慈善活动的，依法享受税收优惠。企业慈善捐赠支出超过法律规定的准予在计算企业所得税应纳税所得额时当年扣除的部分，允许结转以后三年内在计算应纳税所得额时扣除。"⟩
     methods := [.literal]
     conclusion := "企业公益捐赠超出当年税前扣除限额的部分，可在以后连续三个纳税年度（donationYear + 1 至 donationYear + 3）顺次结转扣除，满三年未扣完的余额自动失效。"
     scopeNote := "仅核算企业所得税超额结转三年窗口（以完整纳税年度计，不使用 1095 天固定日数近似）；自然人及个体工商户捐赠不适用本款三年结转规则。"
     assumptions := ["各年度可用扣除空间 room1..room3 为扣除当年新增捐赠后的剩余法定限额（人民币分）。"] },
   fun x =>
     let d0 := min x.donationFen x.currentYearCapFen
     let ex0 := x.donationFen - d0
     let u1 := min ex0 x.year1RoomFen
     let ex1 := ex0 - u1
     let u2 := min ex1 x.year2RoomFen
     let ex2 := ex1 - u2
     let u3 := min ex2 x.year3RoomFen
     let exp := ex2 - u3
     ⟨d0, ex0, u1, u2, u3, exp, x.donationYear + 3⟩⟩

/-- 企业捐赠三年结转守恒与届满边界全称定理：
对任意金额与三年度可用限额，当年扣除、三年结转扣除与届满失效额之和恒精确等于捐赠总额，
且三年结转使用额与失效额之和恒等于初始超限额，最晚可用年度恒为 `donationYear + 3`。 -/
theorem art87_carryforward_conservation (x : EnterpriseCarryforwardInput) :
    let r := enterpriseDonationCarryforward.expected x
    r.deductedYear0 + r.initialExcess = x.donationFen ∧
    r.usedYear1 + r.usedYear2 + r.usedYear3 + r.expiredAfterYear3 = r.initialExcess ∧
    r.lastEligibleTaxYear = x.donationYear + 3 := by
  unfold enterpriseDonationCarryforward
  dsimp only
  omega

/-- 第 87 条第 2 款境外慈善捐赠物资进口关税与进口环节增值税减免。 -/
@[legal_model] def overseasDonationGoodsTaxRelief :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 87 "2",
        "境外捐赠用于慈善活动的物资，依法减征或者免征进口关税和进口环节增值税。"⟩
     methods := [.literal]
     conclusion := "同时满足境外捐赠、标的为物资且用于慈善活动三要件的，依法减征或免征进口关税和进口环节增值税。"
     scopeNote := "具体免税品种目录与海关核验程序依财政部、海关总署、税务总局配套公告执行。"
     externalFacts := ["是否境外捐赠、是否属实物物资、是否用于慈善活动。"] },
   fun fromOverseas isGoods forCharity => FactStatus.all [fromOverseas, isGoods, forCharity]⟩

theorem art87_overseas_goods_iff (o g c : FactStatus) :
    (overseasDonationGoodsTaxRelief.expected o g c = .established ↔
      o = .established ∧ g = .established ∧ c = .established) ∧
    (overseasDonationGoodsTaxRelief.expected o g c = .negated ↔
      o = .negated ∨ g = .negated ∨ c = .negated) := by
  constructor <;> simp [overseasDonationGoodsTaxRelief, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-! ## 第 91–93 条：过户费免征、特殊优惠三领域与慈善服务设施用地限制 -/

@[legal_model, legal_non_action] inductive TransferFeeExemptAsset where
  | physicalGoods
  | securities
  | equity
  | intellectualProperty
  deriving DecidableEq, Repr

@[legal_model] def transferFeeExemptAssets : LegalModel (List TransferFeeExemptAsset) :=
  ⟨{ source := ⟨.fromFamily family .v2023 91 "1",
        "捐赠人向慈善组织捐赠实物、有价证券、股权和知识产权的，依法免征权利转让的相关行政事业性费用。"⟩
     methods := [.literal]
     conclusion := "列举实物、有价证券、股权和知识产权四类向慈善组织捐赠时免征权利转让行政事业性费用的财产。"
     scopeNote := "条文未含直接向受益人捐赠，亦不含非行政事业性商业交易佣金。" },
   [.physicalGoods, .securities, .equity, .intellectualProperty]⟩

@[legal_model] def transferFeeExemptAssetTerms :
    LegalModel.EnumerationMapping transferFeeExemptAssets where
  entries := [
    ("实物", [.physicalGoods]),
    ("有价证券", [.securities]),
    ("股权", [.equity]),
    ("知识产权", [.intellectualProperty])]

@[legal_model] def transferFeeExemptionCheck :
    LegalModel (FactStatus → Option TransferFeeExemptAsset → FactStatus) :=
  ⟨{ source := transferFeeExemptAssets.reading.source
     methods := [.literal]
     conclusion := "须同时满足受赠方为慈善组织且捐赠标的属于四类法定权利财产，方可适用第91条行政事业性费用免征；直接向受益人捐赠（toCharityOrg = negated）不适用。"
     scopeNote := "区分于第35条允许直接向受益人捐赠的一般渠道规则。"
     externalFacts := ["是否向慈善组织捐赠、捐赠财产是否属四类权利转让标的。"] },
   fun toCharityOrg assetOpt =>
     match assetOpt with
     | none => .negated
     | some a => if transferFeeExemptAssets.expected.contains a then toCharityOrg else .negated⟩

theorem art91_direct_donation_not_fee_exempt (a : TransferFeeExemptAsset) :
    transferFeeExemptionCheck.expected .negated (some a) = .negated ∧
    transferFeeExemptionCheck.expected .established (some a) = .established := by
  cases a <;> decide

theorem art91_transfer_fee_exemption_complete_iff (toOrg : FactStatus)
    (a : Option TransferFeeExemptAsset) :
    (transferFeeExemptionCheck.expected toOrg a = .established ↔ a.isSome ∧ toOrg = .established) ∧
    (transferFeeExemptionCheck.expected toOrg a = .negated ↔ a = none ∨ toOrg = .negated) := by
  cases a with
  | none => cases toOrg <;> decide
  | some x => cases x <;> cases toOrg <;> decide

@[legal_model, legal_non_action] inductive SpecialIncentiveDomain where
  | povertyAlleviation
  | majorEmergencyResponse
  | majorNationalStrategy
  deriving DecidableEq, Repr

@[legal_model] def specialIncentiveDomains : LegalModel (List SpecialIncentiveDomain) :=
  ⟨{ source := ⟨.fromFamily family .v2023 92 "1",
        "国家对开展扶贫济困、参与重大突发事件应对、参与重大国家战略的慈善活动，实行特殊的优惠政策。"⟩
     methods := [.literal]
     conclusion := "2023年修正后，第92条将特殊优惠政策适用域扩展为扶贫济困、参与重大突发事件应对与参与重大国家战略三类。"
     scopeNote := "仅界定特殊优惠政策适用范围，具体优惠力度由配套政策明确。" },
   [.povertyAlleviation, .majorEmergencyResponse, .majorNationalStrategy]⟩

@[legal_model] def specialIncentiveDomainTerms :
    LegalModel.EnumerationMapping specialIncentiveDomains where
  entries := [
    ("扶贫济困", [.povertyAlleviation]),
    ("参与重大突发事件应对", [.majorEmergencyResponse]),
    ("参与重大国家战略", [.majorNationalStrategy])]

@[legal_model] def specialPreferentialEligibility :
    LegalModel (Option SpecialIncentiveDomain → FactStatus → FactStatus) :=
  ⟨{ source := specialIncentiveDomains.reading.source
     methods := [.literal]
     conclusion := "慈善活动归入第92条三类重点领域之一时，落入国家特殊优惠政策范围。"
     scopeNote := "非此三类领域仅享受一般慈善优惠。"
     externalFacts := ["活动是否归入三类特殊领域、是否属依法开展的慈善活动。"] },
   fun domOpt isCharityAct =>
     match domOpt with
     | none => .negated
     | some d => if specialIncentiveDomains.expected.contains d then isCharityAct else .negated⟩

theorem art92_special_incentive_iff (d : SpecialIncentiveDomain) (c : FactStatus) :
    specialPreferentialEligibility.expected (some d) c = c := by
  cases d <;> cases c <;> decide

theorem art92_special_preferential_complete_iff (d : Option SpecialIncentiveDomain) (c : FactStatus) :
    (specialPreferentialEligibility.expected d c = .established ↔ d.isSome ∧ c = .established) ∧
    (specialPreferentialEligibility.expected d c = .negated ↔ d = none ∨ c = .negated) := by
  cases d with
  | none => cases c <;> decide
  | some x => cases x <;> cases c <;> decide

/-- 第 93 条慈善服务设施用地资格（严格限定第 3 条第 1–2 项）及禁止擅改用途。 -/
@[legal_model] structure CharityLandUseInput where
  isCharityOrg : FactStatus
  activityCategory : CharityCategory
  needsCharityServiceFacilityLand : FactStatus
  changingLandUse : FactStatus
  completedStatutoryChangeProcedure : FactStatus

@[legal_model] structure CharityLandUseOutcome where
  eligibleToApplyAllocatedOrCollectiveLand : FactStatus
  landUseChangeLawful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def charityFacilityLandUse :
    LegalModel (CharityLandUseInput → CharityLandUseOutcome) :=
  ⟨{ source := ⟨.fromFamily family .v2023 93 "1",
        "慈善组织开展本法第三条第一项、第二项规定的慈善活动需要慈善服务设施用地的，可以依法申请使用国有划拨土地或者农村集体建设用地。慈善服务设施用地非经法定程序不得改变用途。"⟩
     supporting := [⟨charityCategories.reading.source, .relatedProvision, "转引第3条第1项扶贫济困与第2项扶老救孤恤病助残优抚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "仅慈善组织开展第3条第（一）（二）项活动且确需慈善服务设施用地时，方可依法申请国有划拨土地或农村集体建设用地；改变用途须经法定程序。"
     scopeNote := "开展第3条第（三）至（六）项活动（如灾害救助、教育环保）不得径依本条申请划拨或集体建设用地。"
     externalFacts := ["是否慈善组织、活动所属第3条类目、是否需要设施用地、是否拟改用途及是否履行法定程序。"] },
   fun x =>
     let catEligible := match x.activityCategory with
       | .povertyAlleviation | .careForVulnerable => FactStatus.established
       | _ => FactStatus.negated
     let applyOk := FactStatus.all [x.isCharityOrg, catEligible, x.needsCharityServiceFacilityLand]
     let changeOk := match x.changingLandUse with
       | .negated => .established
       | .undetermined => .undetermined
       | .established => x.completedStatutoryChangeProcedure
     ⟨applyOk, changeOk⟩⟩

/-- 第 93 条用地类目严守定理：扶贫济困与扶老助残符合申请资格，而突发事件救助、科教文卫体、生态环保及其他公益活动均不符合第 93 条申请资格。 -/
theorem art93_land_strictly_limited_to_art3_items_1_and_2 :
    (charityFacilityLandUse.expected ⟨.established, .povertyAlleviation, .established, .negated, .negated⟩).eligibleToApplyAllocatedOrCollectiveLand = .established ∧
    (charityFacilityLandUse.expected ⟨.established, .careForVulnerable, .established, .negated, .negated⟩).eligibleToApplyAllocatedOrCollectiveLand = .established ∧
    (charityFacilityLandUse.expected ⟨.established, .emergencyDisasterRelief, .established, .negated, .negated⟩).eligibleToApplyAllocatedOrCollectiveLand = .negated ∧
    (charityFacilityLandUse.expected ⟨.established, .educationScienceCultureHealthSports, .established, .negated, .negated⟩).eligibleToApplyAllocatedOrCollectiveLand = .negated ∧
    (charityFacilityLandUse.expected ⟨.established, .environmentalProtection, .established, .negated, .negated⟩).eligibleToApplyAllocatedOrCollectiveLand = .negated ∧
    (charityFacilityLandUse.expected ⟨.established, .otherPublicWelfare, .established, .negated, .negated⟩).eligibleToApplyAllocatedOrCollectiveLand = .negated := by
  decide

theorem art93_charity_land_use_complete_iff (x : CharityLandUseInput) :
    ((charityFacilityLandUse.expected x).eligibleToApplyAllocatedOrCollectiveLand = .established ↔
      x.isCharityOrg = .established ∧
      (x.activityCategory = .povertyAlleviation ∨ x.activityCategory = .careForVulnerable) ∧
      x.needsCharityServiceFacilityLand = .established) ∧
    ((charityFacilityLandUse.expected x).eligibleToApplyAllocatedOrCollectiveLand = .negated ↔
      x.isCharityOrg = .negated ∨
      (x.activityCategory ≠ .povertyAlleviation ∧ x.activityCategory ≠ .careForVulnerable) ∨
      x.needsCharityServiceFacilityLand = .negated) ∧
    ((charityFacilityLandUse.expected x).landUseChangeLawful = .established ↔
      x.changingLandUse = .negated ∨
      (x.changingLandUse = .established ∧ x.completedStatutoryChangeProcedure = .established)) ∧
    ((charityFacilityLandUse.expected x).landUseChangeLawful = .negated ↔
      x.changingLandUse = .established ∧ x.completedStatutoryChangeProcedure = .negated) := by
  rcases x with ⟨org, cat, need, chg, proc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases org <;> cases cat <;> cases need <;>
      simp [charityFacilityLandUse, FactStatus.all, FactStatus.and]
  · cases org <;> cases cat <;> cases need <;>
      simp [charityFacilityLandUse, FactStatus.all, FactStatus.and]
  · cases chg <;> cases proc <;> simp [charityFacilityLandUse]
  · cases chg <;> cases proc <;> simp [charityFacilityLandUse]

/-! ## 第 94–102 条：金融、政府购买服务、社区、文化、冠名、表彰信用与涉外合作 -/

/-- 第 94–96 条金融支持、政府购买服务公开及社区慈善促进。 -/
@[legal_model] structure SupportEcosystemInput where
  financialServiceForCharityOrTrust : FactStatus
  govPurchasesFromQualifiedCharity : FactStatus
  disclosedPerProcurementLaw : FactStatus
  communityCharitySupported : FactStatus

@[legal_model] def supportEcosystemCompliance :
    LegalModel (SupportEcosystemInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 95 "1",
        "各级人民政府及其有关部门可以依法通过购买服务等方式，支持符合条件的慈善组织向社会提供服务，并依照有关政府采购的法律法规向社会公开相关情况。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 94 "1",
         "国家为慈善事业提供金融政策支持，鼓励金融机构为慈善组织、慈善信托提供融资和结算等金融服务。"⟩,
        .relatedProvision, "第94条金融政策支持。"⟩,
       ⟨⟨.fromFamily family .v2023 95 "2",
         "国家鼓励在慈善领域应用现代信息技术；鼓励社会力量通过公益创投、孵化培育、人员培训、项目指导等方式，为慈善组织提供资金支持和能力建设服务。"⟩,
        .relatedProvision, "第95条第2款现代信息技术与能力建设。"⟩,
       ⟨⟨.fromFamily family .v2023 96 "1",
         "国家鼓励有条件的地方设立社区慈善组织，加强社区志愿者队伍建设，发展社区慈善事业。"⟩,
        .relatedProvision, "第96条社区慈善组织与志愿者队伍建设。"⟩]
     methods := [.literal]
     conclusion := "分别评估金融服务支持（第94条）、政府向合格慈善组织购买服务且依法依政府采购法公开（第95条）、以及社区慈善促进（第96条）。"
     scopeNote := "政府购买服务须同时满足对象合格与依法公开两项约束。"
     externalFacts := ["金融服务支持、政府购买服务主体资格与采购公开状态、社区慈善建设状态。"] },
   fun x =>
     (x.financialServiceForCharityOrTrust,
      x.govPurchasesFromQualifiedCharity.and x.disclosedPerProcurementLaw,
      x.communityCharitySupported)⟩

theorem art94_financial_service_support_iff (x : SupportEcosystemInput) :
    ((supportEcosystemCompliance.expected x).1 = .established ↔
      x.financialServiceForCharityOrTrust = .established) ∧
    ((supportEcosystemCompliance.expected x).1 = .negated ↔
      x.financialServiceForCharityOrTrust = .negated) := ⟨Iff.rfl, Iff.rfl⟩

theorem art96_community_charity_support_iff (x : SupportEcosystemInput) :
    ((supportEcosystemCompliance.expected x).2.2 = .established ↔
      x.communityCharitySupported = .established) ∧
    ((supportEcosystemCompliance.expected x).2.2 = .negated ↔
      x.communityCharitySupported = .negated) := ⟨Iff.rfl, Iff.rfl⟩

theorem art95_gov_purchase_requires_procurement_disclosure (q d : FactStatus) :
    ((supportEcosystemCompliance.expected ⟨.established, q, d, .established⟩).2.1 = .established ↔
      q = .established ∧ d = .established) ∧
    ((supportEcosystemCompliance.expected ⟨.established, q, d, .established⟩).2.1 = .negated ↔
      q = .negated ∨ d = .negated) :=
  ⟨FactStatus.and_eq_established_iff q d, FactStatus.and_eq_negated_iff q d⟩

theorem support_ecosystem_complete_iff (x : SupportEcosystemInput) :
    ((supportEcosystemCompliance.expected x).1 = .established ↔
      x.financialServiceForCharityOrTrust = .established) ∧
    ((supportEcosystemCompliance.expected x).1 = .negated ↔
      x.financialServiceForCharityOrTrust = .negated) ∧
    ((supportEcosystemCompliance.expected x).2.1 = .established ↔
      x.govPurchasesFromQualifiedCharity = .established ∧ x.disclosedPerProcurementLaw = .established) ∧
    ((supportEcosystemCompliance.expected x).2.1 = .negated ↔
      x.govPurchasesFromQualifiedCharity = .negated ∨ x.disclosedPerProcurementLaw = .negated) ∧
    ((supportEcosystemCompliance.expected x).2.2 = .established ↔
      x.communityCharitySupported = .established) ∧
    ((supportEcosystemCompliance.expected x).2.2 = .negated ↔
      x.communityCharitySupported = .negated) :=
  ⟨Iff.rfl, Iff.rfl, FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _,
   Iff.rfl, Iff.rfl⟩

/-- 第 97–98 条学校慈善文化教育、媒体公益宣传与社会场所便利支持。 -/
@[legal_model] structure CultureAndVenueInput where
  schoolIntegratesCharityCulture : FactStatus
  mediaConductsCharityPublicity : FactStatus
  orgProvidesVenueFacilitation : FactStatus

@[legal_model] def cultureAndVenuePromotion :
    LegalModel (CultureAndVenueInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 97 "2",
        "学校等教育机构应当将慈善文化纳入教育教学内容。国家鼓励高等学校培养慈善专业人才，支持高等学校和科研机构开展慈善理论研究。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 97 "1", "国家采取措施弘扬慈善文化，培育公民慈善意识。"⟩,
        .relatedProvision, "第97条第1款弘扬慈善文化。"⟩,
       ⟨⟨.fromFamily family .v2023 97 "3",
         "广播、电视、报刊、互联网等媒体应当积极开展慈善公益宣传活动，普及慈善知识，传播慈善文化。"⟩,
        .relatedProvision, "第97条第3款媒体慈善公益宣传义务。"⟩,
       ⟨⟨.fromFamily family .v2023 98 "1",
         "国家鼓励企业事业单位和其他组织为开展慈善活动提供场所和其他便利条件。"⟩,
        .relatedProvision, "第98条社会场所便利支持。"⟩]
     methods := [.literal]
     conclusion := "学校等教育机构纳入教学内容与媒体开展公益宣传属第97条应当义务，第98条场所便利属鼓励性倡导。"
     scopeNote := "分别独立输出三类主体的履职状态。"
     externalFacts := ["学校教育纳入状态、媒体公益宣传状态、企事业单位场所支持状态。"] },
   fun x => (x.schoolIntegratesCharityCulture, x.mediaConductsCharityPublicity, x.orgProvidesVenueFacilitation)⟩

theorem art98_venue_facilitation_iff (x : CultureAndVenueInput) :
    ((cultureAndVenuePromotion.expected x).2.2 = .established ↔
      x.orgProvidesVenueFacilitation = .established) ∧
    ((cultureAndVenuePromotion.expected x).2.2 = .negated ↔
      x.orgProvidesVenueFacilitation = .negated) := ⟨Iff.rfl, Iff.rfl⟩

theorem art97_school_and_media_obligations (s m v : FactStatus) :
    cultureAndVenuePromotion.expected ⟨s, m, v⟩ = (s, m, v) := rfl

/-- 第 99 条捐赠人项目冠名纪念权（须经受益人同意，且法定需批准的须获批准）。 -/
@[legal_model] structure DonorNamingInput where
  beneficiaryConsented : FactStatus
  lawRequiresApproval : FactStatus
  approvalObtained : FactStatus

@[legal_model] def donorNamingRight : LegalModel (DonorNamingInput → FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 99 "1",
        "经受益人同意，捐赠人对其捐赠的慈善项目可以冠名纪念，法律法规规定需要批准的，从其规定。"⟩
     methods := [.literal]
     conclusion := "捐赠人对其捐赠项目冠名纪念必须先经受益人同意；若法律法规规定需要批准，还须取得法定批准。"
     scopeNote := "捐赠人无权未经受益人同意单方冠名。"
     externalFacts := ["受益人是否同意冠名、法律法规是否要求批准、是否已取得批准。"] },
   fun x =>
     let appOk := match x.lawRequiresApproval with
       | .negated => .established
       | .undetermined => .undetermined
       | .established => x.approvalObtained
     x.beneficiaryConsented.and appOk⟩

theorem art99_naming_requires_beneficiary_consent_and_approval (req app : FactStatus) :
    donorNamingRight.expected ⟨.negated, req, app⟩ = .negated ∧
    donorNamingRight.expected ⟨.established, .established, app⟩ = app ∧
    donorNamingRight.expected ⟨.established, .negated, app⟩ = .established := by
  cases req <;> cases app <;> decide

theorem art99_donor_naming_complete_iff (x : DonorNamingInput) :
    (donorNamingRight.expected x = .established ↔
      x.beneficiaryConsented = .established ∧
      (x.lawRequiresApproval = .negated ∨
       (x.lawRequiresApproval = .established ∧ x.approvalObtained = .established))) ∧
    (donorNamingRight.expected x = .negated ↔
      x.beneficiaryConsented = .negated ∨
      (x.lawRequiresApproval = .established ∧ x.approvalObtained = .negated)) := by
  rcases x with ⟨bc, req, app⟩
  cases bc <;> cases req <;> cases app <;> decide

/-- 第 100–102 条：慈善表彰、信用记录激励与慈善组织涉外捐赠合作批准备案。 -/
@[legal_model] structure CommendationCreditOverseasInput where
  outstandingContribution : FactStatus
  countyPlusGovOrDeptCommends : FactStatus
  recordsIncludedInCreditSystem : FactStatus
  charityAcceptsOverseasDonationOrCooperates : FactStatus
  completedStateApprovalAndFiling : FactStatus

@[legal_model] def commendationCreditAndOverseas :
    LegalModel (CommendationCreditOverseasInput → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨.fromFamily family .v2023 102 "2",
        "慈善组织接受境外慈善捐赠、与境外组织或者个人合作开展慈善活动的，根据国家有关规定履行批准、备案程序。"⟩
     supporting := [
       ⟨⟨.fromFamily family .v2023 100 "1",
         "国家建立慈善表彰制度，对在慈善事业发展中做出突出贡献的自然人、法人和非法人组织，由县级以上人民政府或者有关部门予以表彰。"⟩,
        .relatedProvision, "第100条县级以上政府或部门慈善表彰。"⟩,
       ⟨⟨.fromFamily family .v2023 101 "1",
         "县级以上人民政府民政等有关部门将慈善捐赠、志愿服务记录等信息纳入相关主体信用记录，健全信用激励制度。"⟩,
        .relatedProvision, "第101条慈善捐赠与志愿服务信用激励。"⟩,
       ⟨⟨.fromFamily family .v2023 102 "1", "国家鼓励开展慈善国际交流与合作。"⟩,
        .relatedProvision, "第102条第1款鼓励国际交流合作。"⟩]
     methods := [.literal]
     conclusion := "依次核验第100条表彰适格性、第101条信用激励纳入、以及第102条第2款慈善组织涉外捐赠/合作的国家批准与备案义务。"
     scopeNote := "涉外捐赠与合作情况亦须同时写入第13条年度报告。"
     externalFacts := ["突出贡献与表彰机关层级、信用记录纳入状态、是否存在涉外捐赠合作及国家批准备案履行情况。"] },
   fun x =>
     let overseasOk := match x.charityAcceptsOverseasDonationOrCooperates with
       | .negated => .established
       | .undetermined => .undetermined
       | .established => x.completedStateApprovalAndFiling
     (x.outstandingContribution.and x.countyPlusGovOrDeptCommends,
      x.recordsIncludedInCreditSystem, overseasOk)⟩

theorem art100_commendation_eligibility_iff (x : CommendationCreditOverseasInput) :
    ((commendationCreditAndOverseas.expected x).1 = .established ↔
      x.outstandingContribution = .established ∧ x.countyPlusGovOrDeptCommends = .established) ∧
    ((commendationCreditAndOverseas.expected x).1 = .negated ↔
      x.outstandingContribution = .negated ∨ x.countyPlusGovOrDeptCommends = .negated) :=
  ⟨FactStatus.and_eq_established_iff x.outstandingContribution x.countyPlusGovOrDeptCommends,
   FactStatus.and_eq_negated_iff x.outstandingContribution x.countyPlusGovOrDeptCommends⟩

theorem art101_credit_incentive_inclusion_iff (x : CommendationCreditOverseasInput) :
    ((commendationCreditAndOverseas.expected x).2.1 = .established ↔
      x.recordsIncludedInCreditSystem = .established) ∧
    ((commendationCreditAndOverseas.expected x).2.1 = .negated ↔
      x.recordsIncludedInCreditSystem = .negated) := ⟨Iff.rfl, Iff.rfl⟩

theorem art102_overseas_requires_approval_and_filing (a : FactStatus) :
    (commendationCreditAndOverseas.expected ⟨.established, .established, .established, .established, a⟩).2.2 = a ∧
    (commendationCreditAndOverseas.expected ⟨.established, .established, .established, .negated, a⟩).2.2 = .established := by
  cases a <;> decide

theorem art102_overseas_complete_iff (x : CommendationCreditOverseasInput) :
    ((commendationCreditAndOverseas.expected x).2.2 = .established ↔
      x.charityAcceptsOverseasDonationOrCooperates = .negated ∨
      (x.charityAcceptsOverseasDonationOrCooperates = .established ∧
       x.completedStateApprovalAndFiling = .established)) ∧
    ((commendationCreditAndOverseas.expected x).2.2 = .negated ↔
      x.charityAcceptsOverseasDonationOrCooperates = .established ∧
      x.completedStateApprovalAndFiling = .negated) := by
  rcases x with ⟨oc, cg, cr, ov, comp⟩
  cases ov <;> cases comp <;> simp [commendationCreditAndOverseas]

-- 纯内核回归验证
example : enterpriseDonationCarryforward.expected ⟨2025, 1000, 300, 200, 200, 100⟩ =
    ⟨300, 700, 200, 200, 100, 200, 2028⟩ ∧
    enterpriseDonationCarryforward.expected ⟨2025, 500, 600, 0, 0, 0⟩ =
    ⟨500, 0, 0, 0, 0, 0, 2028⟩ := by decide

end CnLaw.Semantics.Social.CharityLaw.PromotionMeasures
