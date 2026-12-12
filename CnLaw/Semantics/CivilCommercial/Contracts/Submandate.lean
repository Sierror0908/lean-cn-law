import CnLaw.Kernel.RulePair

/-!
《中华人民共和国民法典》第九百二十三条（2021-01-01 施行）。
只评价已经发生的转委托。输入为已认定事实，false 不表示证据不足。
See docs/submandate.md and corpus/civil_code_contracts.md.
-/
namespace CnLaw.Semantics.Submandate

structure Facts where
  priorConsent : Bool
  ratified : Bool
  emergency : Bool
  protectsPrincipal : Bool
  necessary : Bool
  deriving Repr

inductive Scope where
  | selectionAndInstructionsOnly
  | thirdPartyActs
  /-- 但书排除本句的一般归责，其他责任未决。 -/
  | defaultExcluded
  deriving DecidableEq, Repr

structure Effects where
  /-- 本条是否明示委托人可就委托事务直接指示第三人。 -/
  directInstructions : Bool
  liability : Scope
  deriving DecidableEq, Repr

def approved (f : Facts) : Bool := f.priorConsent || f.ratified

/-- 末句但书只阻却未经同意或追认时的第三人行为归责。 -/
def defaultRule : RulePair.Rule Facts Scope where
  applies f := !approved f
  blocked f := f.emergency && f.protectsPrincipal && f.necessary
  effect := .thirdPartyActs

def evaluate (f : Facts) : Effects :=
  if approved f then ⟨true, .selectionAndInstructionsOnly⟩
  else if defaultRule.active f then ⟨false, defaultRule.effect⟩
  else ⟨false, .defaultExcluded⟩

theorem direct_iff (f : Facts) :
    (evaluate f).directInstructions = true ↔ f.priorConsent = true ∨ f.ratified = true := by
  simp only [evaluate]
  split <;> simp_all [approved]
  split <;> rfl

theorem limited_iff (f : Facts) :
    (evaluate f).liability = .selectionAndInstructionsOnly ↔
      (evaluate f).directInstructions = true := by
  unfold evaluate
  split
  · simp
  · split <;> simp [defaultRule]

theorem thirdPartyActs_iff (f : Facts) :
    (evaluate f).liability = .thirdPartyActs ↔
      f.priorConsent = false ∧ f.ratified = false ∧
        (f.emergency = false ∨ f.protectsPrincipal = false ∨ f.necessary = false) := by
  simp [evaluate, RulePair.Rule.active, defaultRule, approved]
  <;> grind

theorem excluded_iff (f : Facts) :
    (evaluate f).liability = .defaultExcluded ↔
      f.priorConsent = false ∧ f.ratified = false ∧
        f.emergency = true ∧ f.protectsPrincipal = true ∧ f.necessary = true := by
  simp [evaluate, RulePair.Rule.active, defaultRule, approved]
  <;> grind

theorem emergency_without_approval (f : Facts)
    (hc : f.priorConsent = false) (hr : f.ratified = false)
    (he : f.emergency = true) (hp : f.protectsPrincipal = true) (hn : f.necessary = true) :
    evaluate f = ⟨false, .defaultExcluded⟩ := by
  simp [evaluate, RulePair.Rule.active, defaultRule, approved, hc, hr, he, hp, hn]

theorem ratification_eq_consent (f : Facts) :
    evaluate { f with priorConsent := false, ratified := true } =
    evaluate { f with priorConsent := true, ratified := false } := by
  simp [evaluate, approved]

/-- 对任意事实，刻画追认恰好使一般归责转为选任及指示责任的条件。 -/
theorem ratification_transition_iff (f : Facts) :
    (evaluate f = ⟨false, .thirdPartyActs⟩ ∧
      evaluate { f with ratified := true } = ⟨true, .selectionAndInstructionsOnly⟩) ↔
    f.priorConsent = false ∧ f.ratified = false ∧
      ¬ (f.emergency = true ∧ f.protectsPrincipal = true ∧ f.necessary = true) := by
  simp [evaluate, RulePair.Rule.active, defaultRule, approved]
  <;> grind

end CnLaw.Semantics.Submandate
