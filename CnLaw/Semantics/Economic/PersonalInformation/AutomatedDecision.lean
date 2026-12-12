import CnLawNational.N.Economic.S064

/-!
《中华人民共和国个人信息保护法》第 24 条第 2、3 款（2021-11-01 施行）。
假定本法适用。自动化决策按第 73 条第 1 款第 2 项认定，便捷性与重大影响由外部认定。
-/
namespace CnLaw.Semantics.AutomatedDecision

open CnLawNational.N.Economic.S064

theorem source_locations :
    (items.any fun it => it.loc.sec.articleNo == 24 && it.loc.path == "2" && it.loc.inForce) = true ∧
    (items.any fun it => it.loc.sec.articleNo == 24 && it.loc.path == "3" && it.loc.inForce) = true := by
  decide

/-- 每次只检查一项活动，独立渠道分别检查。各触发事实均限于通过自动化决策向个人实施的相应活动。 -/
structure Outreach where
  automatedPush : Bool
  automatedMarketing : Bool
  simultaneousNonTargeted : Bool
  convenientRefusal : Bool

inductive Choice where
  | outside | met | missing
  deriving DecidableEq, Repr

def choice (o : Outreach) : Choice :=
  if o.automatedPush || o.automatedMarketing then
    if o.simultaneousNonTargeted || o.convenientRefusal then .met else .missing
  else .outside

theorem outside_iff (o : Outreach) :
    choice o = .outside ↔ o.automatedPush = false ∧ o.automatedMarketing = false := by
  cases o
  decide +revert

theorem met_iff (o : Outreach) :
    choice o = .met ↔ (o.automatedPush = true ∨ o.automatedMarketing = true) ∧
      (o.simultaneousNonTargeted = true ∨ o.convenientRefusal = true) := by
  cases o
  decide +revert

theorem missing_iff (o : Outreach) :
    choice o = .missing ↔ (o.automatedPush = true ∨ o.automatedMarketing = true) ∧
      o.simultaneousNonTargeted = false ∧ o.convenientRefusal = false := by
  cases o
  decide +revert

/-- mixed 仍构成自动化决策，但并非仅通过自动化决策作出。 -/
inductive Mode where
  | nonAutomated | mixed | solelyAutomated
  deriving DecidableEq

structure Decision where
  mode : Mode
  majorImpact : Bool

structure Rights where
  requestExplanation : Bool
  refuseSoleAutomation : Bool
  currentDecisionCoveredByRefusal : Bool
  deriving DecidableEq, Repr

def rights (d : Decision) : Rights :=
  let triggered := d.majorImpact && d.mode != .nonAutomated
  ⟨triggered, triggered, triggered && d.mode == .solelyAutomated⟩

theorem rights_iff (d : Decision) :
    ((rights d).requestExplanation = true ↔ d.majorImpact = true ∧ d.mode ≠ .nonAutomated) ∧
    ((rights d).refuseSoleAutomation = true ↔ d.majorImpact = true ∧ d.mode ≠ .nonAutomated) ∧
    ((rights d).currentDecisionCoveredByRefusal = true ↔
      d.majorImpact = true ∧ d.mode = .solelyAutomated) := by
  rcases d with ⟨mode, major⟩
  cases mode <;> simp [rights]

/-- 分开评估同一人的推送或营销与可能另行作出的决定。 -/
def assess (o : Outreach) (d : Decision) : Choice × Rights := (choice o, rights d)

theorem choice_independent (o : Outreach) (d d' : Decision) :
    (assess o d).1 = (assess o d').1 := rfl

theorem rights_independent (o o' : Outreach) (d : Decision) :
    (assess o d).2 = (assess o' d).2 := rfl

theorem repair_preserves_rights (o : Outreach) (d : Decision) (h : choice o = .missing) :
    assess { o with convenientRefusal := true } d = (.met, (assess o d).2) ∧
    assess { o with simultaneousNonTargeted := true } d = (.met, (assess o d).2) := by
  have trigger := ((missing_iff o).mp h).1
  simp [assess, met_iff, trigger]

theorem major_decision_modes (o : Outreach) :
    (assess o ⟨.solelyAutomated, true⟩).2 = ⟨true, true, true⟩ ∧
    (assess o ⟨.mixed, true⟩).2 = ⟨true, true, false⟩ := by
  exact ⟨rfl, rfl⟩

def demoOutput : IO Unit := do
  let (result, r) := assess ⟨false, true, false, true⟩ ⟨.solelyAutomated, true⟩
  IO.println s!"个保法第24条：自动营销仅有便捷拒绝，选择条件={repr result}。另有重大纯自动授信决定，说明请求权={r.requestExplanation}，可拒绝该纯自动方式={r.currentDecisionCoveredByRefusal}。"

end CnLaw.Semantics.AutomatedDecision
