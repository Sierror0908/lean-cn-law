import Init

/-!
# 被代理人死亡后的委托代理行为
《中华人民共和国民法典》（2020-05-28 通过，2021-01-01 施行）
第 173 条第 4 项、第 174 条第 1 款，见 corpus/civil_code_general.md。
第 173 条的终止事由与第 174 条对具体行为的效力判断分开。
仅讨论委托代理。各项事实已查明，时点为同一严格时间轴上的事件序号。
-/

namespace CnLaw.Semantics.AgencyAfterDeath

structure Facts where
  naturalPrincipal : Bool
  withinOriginalAuthority : Bool
  otherTermination : Bool
  death : Nat
  firstAct : Nat  -- 同一代理事务的首次实际实施，不含单纯准备
  assessedAct : Nat
  knows : Bool
  shouldKnow : Bool
  heirsRecognize : Bool
  explicitEndAtCompletion : Bool
  forHeirsBenefit : Bool  -- 本次代理的目的

/-- 只取第 173 条第 4 项中的被代理人死亡一支。 -/
def deathGround (f : Facts) : Bool :=
  f.naturalPrincipal && decide (f.death < f.assessedAct)

/-- 首次实施不得晚于待评行为。其他终止事由包括事务已经完成。 -/
def inScope (f : Facts) : Bool :=
  deathGround f && f.withinOriginalAuthority && !f.otherTermination &&
    decide (f.firstAct ≤ f.assessedAct)

inductive Result where
  | outsideScope
  | effectiveUnder174
  | noBasisUnder174
  deriving DecidableEq, Repr

def assess (f : Facts) : Result :=
  if !inScope f then .outsideScope
  else if (!f.knows && !f.shouldKnow) || f.heirsRecognize || f.explicitEndAtCompletion ||
      (decide (f.firstAct < f.death) && f.forHeirsBenefit) then .effectiveUnder174
  else .noBasisUnder174

theorem outside_iff (f : Facts) :
    assess f = .outsideScope ↔
      f.naturalPrincipal = false ∨ f.assessedAct ≤ f.death ∨
      f.withinOriginalAuthority = false ∨ f.otherTermination = true ∨
      f.assessedAct < f.firstAct := by
  have h : assess f = .outsideScope ↔ inScope f = false := by
    unfold assess
    split <;> simp_all <;> split <;> simp
  rw [h]
  simp only [inScope, deathGround, Bool.and_eq_false_iff, or_assoc]
  simp

theorem effective_iff (f : Facts) :
    assess f = .effectiveUnder174 ↔ inScope f = true ∧
      ((f.knows = false ∧ f.shouldKnow = false) ∨ f.heirsRecognize = true ∨
       f.explicitEndAtCompletion = true ∨ (f.firstAct < f.death ∧ f.forHeirsBenefit = true)) := by
  simp [assess, or_assoc]
  grind

theorem no_basis_iff (f : Facts) :
    assess f = .noBasisUnder174 ↔ inScope f = true ∧
      (f.knows = true ∨ f.shouldKnow = true) ∧ f.heirsRecognize = false ∧
      f.explicitEndAtCompletion = false ∧ (f.death ≤ f.firstAct ∨ f.forHeirsBenefit = false) := by
  simp [assess]
  grind

/-- 明知或应知只排除第 1 项，另外三项仍各自充分。 -/
theorem aware_iff (f : Facts) (s : inScope f = true)
    (k : f.knows = true ∨ f.shouldKnow = true) :
    assess f = .effectiveUnder174 ↔ f.heirsRecognize = true ∨
      f.explicitEndAtCompletion = true ∨ (f.firstAct < f.death ∧ f.forHeirsBenefit = true) := by
  rcases k with h | h <;> simp [effective_iff, s, h]

/-- 固定其他事实，何时从不知变为明知会改变结论？ -/
theorem knowledge_changes_iff (f : Facts) :
    assess { f with knows := false } ≠ assess { f with knows := true } ↔
      inScope f = true ∧ f.shouldKnow = false ∧ f.heirsRecognize = false ∧
      f.explicitEndAtCompletion = false ∧ (f.death ≤ f.firstAct ∨ f.forHeirsBenefit = false) := by
  simp only [assess, inScope, deathGround]
  simp
  grind

theorem continuation_iff (f : Facts) (s : inScope f = true) (k : f.knows = true)
    (r : f.heirsRecognize = false) (a : f.explicitEndAtCompletion = false) :
    assess f = .effectiveUnder174 ↔ f.firstAct < f.death ∧ f.forHeirsBenefit = true := by
  simp [aware_iff f s (.inl k), r, a]

theorem late_start (f : Facts) (s : inScope f = true) (k : f.knows = true)
    (r : f.heirsRecognize = false) (a : f.explicitEndAtCompletion = false)
    (late : f.death ≤ f.firstAct) : assess f = .noBasisUnder174 :=
  (no_basis_iff f).mpr ⟨s, .inl k, r, a, .inl late⟩

-- 固定死亡时点 2 和待评时点 3，仅移动首次实施时点。
private def exampleFacts : Facts where
  naturalPrincipal := true
  withinOriginalAuthority := true
  otherTermination := false
  death := 2
  firstAct := 1
  assessedAct := 3
  knows := true
  shouldKnow := true
  heirsRecognize := false
  explicitEndAtCompletion := false
  forHeirsBenefit := true

example : assess exampleFacts = .effectiveUnder174 := by decide
example : assess { exampleFacts with firstAct := 3 } = .noBasisUnder174 := by decide
example : assess { exampleFacts with otherTermination := true } = .outsideScope := by decide

end CnLaw.Semantics.AgencyAfterDeath
