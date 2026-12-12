import Std

/-!
# 《民法典》第985–987条：不当得利返还与已不存在的利益

模型以已查明取得利益缺乏法律依据、请求人受有损失且第985条所列例外均不适用为前提。
知情认定和利益存否取自外部证据。第987条输出损失赔偿的请求依据，具体可赔损失另行核定。
-/

namespace CnLaw.Semantics.UnjustEnrichment

inductive Knowledge where
  | neitherKnewNorShouldKnow
  | knewOrShouldKnow
  | unresolved
  deriving DecidableEq

structure ClaimGrounds where
  restitution : Option Bool
  article987Loss : Option Bool
  deriving DecidableEq

/-- `benefitRemains` 为 `some false` 时表示利益已经全部不存在。 -/
def assess (knowledge : Knowledge) (benefitRemains : Option Bool) : ClaimGrounds :=
  match knowledge with
  | .knewOrShouldKnow => ⟨some true, some true⟩
  | .neitherKnewNorShouldKnow => ⟨benefitRemains, some false⟩
  | .unresolved => ⟨if benefitRemains == some true then some true else none, none⟩

theorem art986_exemption_iff (knowledge : Knowledge) (benefitRemains : Option Bool) :
    (assess knowledge benefitRemains).restitution = some false ↔
      knowledge = .neitherKnewNorShouldKnow ∧ benefitRemains = some false := by
  cases knowledge <;> rcases benefitRemains with _ | (_ | _) <;> simp [assess]

theorem restitution_available_iff (knowledge : Knowledge) (benefitRemains : Option Bool) :
    (assess knowledge benefitRemains).restitution = some true ↔
      knowledge = .knewOrShouldKnow ∨ benefitRemains = some true := by
  cases knowledge <;> rcases benefitRemains with _ | (_ | _) <;> simp [assess]

theorem restitution_pending_iff (knowledge : Knowledge) (benefitRemains : Option Bool) :
    (assess knowledge benefitRemains).restitution = none ↔
      (knowledge = .unresolved ∧ benefitRemains ≠ some true) ∨
        (knowledge = .neitherKnewNorShouldKnow ∧ benefitRemains = none) := by
  cases knowledge <;> rcases benefitRemains with _ | (_ | _) <;> simp [assess]

theorem art987_loss_grounds (knowledge : Knowledge) (benefitRemains : Option Bool) :
    let loss := (assess knowledge benefitRemains).article987Loss
    (loss = some true ↔ knowledge = .knewOrShouldKnow) ∧
    (loss = some false ↔ knowledge = .neitherKnewNorShouldKnow) ∧
    (loss = none ↔ knowledge = .unresolved) := by
  cases knowledge <;> simp [assess]

/-- 利益已经不存在，仅改变得利人知情情况的认定。 -/
theorem exhausted_benefit_boundary :
    assess .neitherKnewNorShouldKnow (some false) = ⟨some false, some false⟩ ∧
    assess .knewOrShouldKnow (some false) = ⟨some true, some true⟩ := by
  decide

/-- 利益仍存可支持返还，知情事实待查时损失赔偿依据仍待核。 -/
theorem existing_benefit_pending_knowledge :
    assess .unresolved (some true) = ⟨some true, none⟩ := rfl

end CnLaw.Semantics.UnjustEnrichment
