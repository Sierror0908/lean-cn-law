import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-! E-Commerce Law art. 38 (adopted 2018-08-31, effective 2019-01-01).
National corpus cn_05_052, S052.i_50 and i_51. Inputs are established findings
for one transaction. Absence of knowledge is a finding, not missing evidence. -/
namespace CnLaw.Semantics.ECommercePlatform
open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_model, legal_non_action] inductive Scope where
  | thirdParty
  | outsideAct
  | sellerRole
  | specialRule
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定不属于本条适用范围的案件事实状态，非第38条原文明列词项。"] Scope.outsideAct
attribute [legal_auxiliary "平台自营销售身份的外部事实状态，非第38条原文明列词项。"] Scope.sellerRole
attribute [legal_auxiliary "适用其他特别规定的外部范围状态，非第38条原文明列词项。"] Scope.specialRule

/-- Each finding concerns the particular conduct in its own field. -/
@[legal_model, legal_non_action] inductive Conduct where
  | absent
  | neitherKnewNorShould
  | knew
  | shouldHaveKnown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定不存在相应侵害行为的案件事实状态，非第38条第1款原文明列词项。"] Conduct.absent
attribute [legal_auxiliary "已核定平台既不知道也不应当知道的案件事实状态，非第38条第1款原文明列词项。"] Conduct.neitherKnewNorShould

@[legal_auxiliary "判断平台是否达到知道或应当知道的认知触发条件。"]
def Conduct.notice : Conduct → Bool
  | .knew | .shouldHaveKnown => true
  | _ => false

/-- Causation includes contributing to the same injury with another breach. -/
@[legal_model, legal_non_action] inductive Duty where
  | noBreach
  | breachWithoutCausalHarm
  | breachCausedConsumerHarm
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定未违反相应义务的案件事实状态，非第38条第2款原文明列词项。"] Duty.noBreach
attribute [legal_auxiliary "已核定虽有义务违反但与消费者损害无因果关系的案件事实状态，非第38条第2款原文明列词项。"] Duty.breachWithoutCausalHarm

@[legal_model] structure Facts where
  unsafeGoodsOrServices : Conduct
  otherConsumerInfringement : Conduct
  necessaryMeasuresTaken : Bool
  concernsLifeOrHealth : Bool
  qualificationReview : Duty
  safetyProtection : Duty

/-- Grounds under this article only. No allocation of damages. -/
@[legal_model] structure Grounds where
  jointWithMerchant : Bool
  corresponding : Bool
  deriving DecidableEq, Repr

@[legal_model] def assess (s : Scope) (f : Facts) : Option Grounds :=
  match s with
  | .thirdParty => some {
      jointWithMerchant := (f.unsafeGoodsOrServices.notice || f.otherConsumerInfringement.notice)
        && !f.necessaryMeasuresTaken
      corresponding := f.concernsLifeOrHealth &&
        (f.qualificationReview == .breachCausedConsumerHarm ||
         f.safetyProtection == .breachCausedConsumerHarm) }
  | _ => none

theorem excluded_iff (s : Scope) (f : Facts) :
    assess s f = none ↔ s ≠ .thirdParty := by
  cases s <;> simp [assess]

private theorem notice_iff (c : Conduct) :
    c.notice = true ↔ c = .knew ∨ c = .shouldHaveKnown := by
  cases c <;> decide

theorem joint_iff (s : Scope) (f : Facts) :
    (assess s f).map Grounds.jointWithMerchant = some true ↔
      s = .thirdParty ∧
      ((f.unsafeGoodsOrServices = .knew ∨ f.unsafeGoodsOrServices = .shouldHaveKnown) ∨
       (f.otherConsumerInfringement = .knew ∨ f.otherConsumerInfringement = .shouldHaveKnown)) ∧
      f.necessaryMeasuresTaken = false := by
  cases s <;> simp [assess, notice_iff]

theorem corresponding_iff (s : Scope) (f : Facts) :
    (assess s f).map Grounds.corresponding = some true ↔
      s = .thirdParty ∧ f.concernsLifeOrHealth = true ∧
      (f.qualificationReview = .breachCausedConsumerHarm ∨
       f.safetyProtection = .breachCausedConsumerHarm) := by
  cases s <;> simp [assess]

/-- Holding the entire health inquiry fixed, taking necessary measures
removes precisely the first ground, even when both previously applied. -/
theorem measures_preserve_second (f : Facts) (g : Grounds)
    (h : assess .thirdParty f = some g) :
    assess .thirdParty { f with necessaryMeasuresTaken := true } =
      some ⟨false, g.corresponding⟩ := by
  simp [assess] at h
  subst g
  simp [assess]

theorem second_only_iff (f : Facts) :
    assess .thirdParty f = some ⟨false, true⟩ ↔
      ((f.unsafeGoodsOrServices.notice = false ∧ f.otherConsumerInfringement.notice = false) ∨
        f.necessaryMeasuresTaken = true) ∧
      f.concernsLifeOrHealth = true ∧
      (f.qualificationReview = .breachCausedConsumerHarm ∨
       f.safetyProtection = .breachCausedConsumerHarm) := by
  cases h : f.necessaryMeasuresTaken <;> simp [assess, h]

/-- Even fixing a health-related transaction, all four combinations are reachable. -/
theorem independent (joint second : Bool) :
    ∃ f : Facts, f.concernsLifeOrHealth = true ∧
      assess .thirdParty f = some ⟨joint, second⟩ := by
  refine ⟨⟨if joint then .shouldHaveKnown else .neitherKnewNorShould,
    .absent, false, true, .noBreach,
    if second then .breachCausedConsumerHarm else .breachWithoutCausalHarm⟩, rfl, ?_⟩
  cases joint <;> cases second <;> rfl

@[legal_auxiliary "示例事实：普通商品知情未采取措施。"]
private def ordinaryGoods : Facts :=
  ⟨.absent, .knew, false, false, .noBreach, .noBreach⟩

@[legal_auxiliary "示例事实：关系生命健康服务未尽安全保障义务。"]
private def healthService : Facts :=
  ⟨.neitherKnewNorShould, .absent, false, true, .breachCausedConsumerHarm, .noBreach⟩

example : assess .thirdParty ordinaryGoods = some ⟨true, false⟩ := by decide
example : assess .thirdParty healthService = some ⟨false, true⟩ := by decide

@[legal_auxiliary "交互演示打印输出入口，不构成法律规则。"]
def demoOutput : IO Unit := do
  IO.println s!"电子商务法第38条 (连带, 相应) 普通商品 {repr (assess .thirdParty ordinaryGoods)}"
  IO.println s!"电子商务法第38条 (连带, 相应) 健康服务 {repr (assess .thirdParty healthService)}"

/-! ## 法源—解释绑定与 NormVerify 逐条核验投影（第 38 条） -/

@[legal_model] def assessRule : LegalModel (Scope → Facts → Option Grounds) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "1"
    "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任。").literalModel
    "平台内经营者涉侵害消费者安全或权益且平台知道或应知未采取必要措施的承担连带责任；涉及生命健康未尽审核或安全保障义务致损的承担相应责任。"
    "限电子商务法第38条两款责任成立基础，不作赔偿数额分配。"
    assess
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "2"
        "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，依法承担相应的责任。")
        "第38条第2款关系消费者生命健康的相应责任。"
    ])

@[legal_model] def scopeCoverageModel : LegalModel (List Scope) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "1"
    "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任。").literalModel
    "本条第1款规制平台内经营者第三方交易场景；非本条适用范围、平台自营身份或适用其他特别规定由外部案件事实核定。"
    "仅对第38条第1款明示的平台内经营者第三方交易适用域作正向原文词项映射。"
    [.thirdParty]

@[legal_model] def scopeCoverageMapping : EnumerationMapping scopeCoverageModel :=
  scopeCoverageModel.mapAtoms
    [("平台内经营者", .thirdParty)]

example : scopeCoverageMapping.decode "平台内经营者" = some [.thirdParty] := by
  simp [scopeCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

example : scopeCoverageMapping.decode "电子商务平台经营者" = none := by
  simp [scopeCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

example : scopeCoverageMapping.decode "不符合保障人身、财产安全的要求" = none := by
  simp [scopeCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

example : scopeCoverageMapping.decode "依法" = none := by
  simp [scopeCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

@[legal_model] def conductCoverageModel : LegalModel (List Conduct) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "1"
    "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任。").literalModel
    "本条第1款明示平台知道与应当知道两类肯定认知要件；无侵害行为或既不知也不应知由外部案件事实核定。"
    "仅对第38条第1款明示的“知道”“应当知道”作正向原文词项映射。"
    [.knew, .shouldHaveKnown]

@[legal_model] def conductCoverageMapping : EnumerationMapping conductCoverageModel :=
  conductCoverageModel.mapAtoms
    [("知道", .knew),
     ("应当知道", .shouldHaveKnown)]

example : conductCoverageMapping.decode "知道" = some [.knew] := by
  simp [conductCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

example : conductCoverageMapping.decode "应当知道" = some [.shouldHaveKnown] := by
  simp [conductCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

example : conductCoverageMapping.decode "或者" = none := by
  simp [conductCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

example : conductCoverageMapping.decode "侵害消费者合法权益行为" = none := by
  simp [conductCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

@[legal_model] def dutyCoverageModel : LegalModel (List Duty) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "2"
    "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，依法承担相应的责任。").literalModel
    "本条第2款明示未尽资质资格审核义务或安全保障义务并造成消费者损害这一责任触发状态；未违反义务或违反未致损由外部案件事实核定。"
    "仅对第38条第2款明示的失职致损完整片段作正向原文词项映射。"
    [.breachCausedConsumerHarm]

@[legal_model] def dutyCoverageMapping : EnumerationMapping dutyCoverageModel :=
  dutyCoverageModel.mapAtoms
    [("对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害", .breachCausedConsumerHarm)]

example : dutyCoverageMapping.decode
    "对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害" =
    some [.breachCausedConsumerHarm] := by
  simp [dutyCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

example : dutyCoverageMapping.decode "审核义务" = none := by
  simp [dutyCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

example : dutyCoverageMapping.decode "安全保障义务" = none := by
  simp [dutyCoverageMapping, LegalModel.mapAtoms, LegalModel.EnumerationMapping.ofAtoms, LegalModel.EnumerationMapping.decode]

/-- 第38条两款平台责任逐条对照投影。 -/
@[legal_model, legal_non_action] inductive Art38PlatformLiability where
  | jointLiabilityWithMerchant
  | correspondingHealthLiability
  deriving DecidableEq, Repr

@[legal_model] def art38p1Scope : LegalModel (List Art38PlatformLiability) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "1"
    "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任。").literalModel
    "平台知道或应当知道平台内经营者涉安全或权益侵害未采取必要措施的承担连带责任。"
    "对应第38条第1款。"
    [.jointLiabilityWithMerchant]

@[legal_model] def art38p1Mapping : EnumerationMapping art38p1Scope :=
  art38p1Scope.mapSingleExplicit "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，依法与该平台内经营者承担连带责任"
  [.jointLiabilityWithMerchant]

@[norm_projection] def art38p1Projection : EnumerationProjection art38p1Scope :=
  art38p1Mapping.statement .duty "电子商务平台经营者"
    (decode := art38p1Mapping.decodeWrapped "电子商务平台经营者知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为，未采取必要措施的，")
    (prerequisites := ["知道或者应当知道平台内经营者销售的商品或者提供的服务不符合保障人身、财产安全的要求，或者有其他侵害消费者合法权益行为", "未采取必要措施"])

@[legal_model] def art38p2Scope : LegalModel (List Art38PlatformLiability) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_052", "2018-08-31"⟩ 38 "2"
    "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，依法承担相应的责任。").literalModel
    "对关系消费者生命健康的商品或者服务，平台未尽资质审核或安全保障义务致损的依法承担相应责任。"
    "对应第38条第2款。"
    [.correspondingHealthLiability]

@[legal_model] def art38p2Mapping : EnumerationMapping art38p2Scope :=
  art38p2Scope.mapSingleExplicit "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，依法承担相应的责任"
  [.correspondingHealthLiability]

@[norm_projection] def art38p2Projection : EnumerationProjection art38p2Scope :=
  art38p2Mapping.statement .duty "电子商务平台经营者"
    (decode := art38p2Mapping.decodeWrapped "对关系消费者生命健康的商品或者服务，电子商务平台经营者对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务，造成消费者损害的，")
    (prerequisites := ["对关系消费者生命健康的商品或者服务", "对平台内经营者的资质资格未尽到审核义务，或者对消费者未尽到安全保障义务", "造成消费者损害"])

end CnLaw.Semantics.ECommercePlatform
