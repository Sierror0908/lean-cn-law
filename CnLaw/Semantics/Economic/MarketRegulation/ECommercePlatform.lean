import Std

/-! E-Commerce Law art. 38 (effective 2019-01-01).
National corpus cn_05_052, S052.i_50 and i_51. Inputs are established findings
for one transaction. Absence of knowledge is a finding, not missing evidence. -/
namespace CnLaw.Semantics.ECommercePlatform

inductive Scope where
  | thirdParty
  | outsideAct
  | sellerRole
  | specialRule

/-- Each finding concerns the particular conduct in its own field. -/
inductive Conduct where
  | absent
  | neitherKnewNorShould
  | knew
  | shouldHaveKnown
  deriving DecidableEq

def Conduct.notice : Conduct → Bool
  | .knew | .shouldHaveKnown => true
  | _ => false

/-- Causation includes contributing to the same injury with another breach. -/
inductive Duty where
  | noBreach
  | breachWithoutCausalHarm
  | breachCausedConsumerHarm
  deriving DecidableEq

structure Facts where
  unsafeGoodsOrServices : Conduct
  otherConsumerInfringement : Conduct
  necessaryMeasuresTaken : Bool
  concernsLifeOrHealth : Bool
  qualificationReview : Duty
  safetyProtection : Duty

/-- Grounds under this article only. No allocation of damages. -/
structure Grounds where
  jointWithMerchant : Bool
  corresponding : Bool
  deriving DecidableEq, Repr

def assess (s : Scope) (f : Facts) : Option Grounds :=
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

private def ordinaryGoods : Facts :=
  ⟨.absent, .knew, false, false, .noBreach, .noBreach⟩

private def healthService : Facts :=
  ⟨.neitherKnewNorShould, .absent, false, true, .breachCausedConsumerHarm, .noBreach⟩

example : assess .thirdParty ordinaryGoods = some ⟨true, false⟩ := by decide
example : assess .thirdParty healthService = some ⟨false, true⟩ := by decide

def demoOutput : IO Unit := do
  IO.println s!"电子商务法第38条 (连带, 相应) 普通商品 {repr (assess .thirdParty ordinaryGoods)}"
  IO.println s!"电子商务法第38条 (连带, 相应) 健康服务 {repr (assess .thirdParty healthService)}"

end CnLaw.Semantics.ECommercePlatform
