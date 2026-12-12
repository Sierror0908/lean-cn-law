import CnLaw.Kernel.RulePair

/-! 《中华人民共和国个人信息保护法》第五十七条（2021-11-01 施行）。
Assume the Act applies to this handler. Facts concern one incident and one
affected individual. Neither possibility nor effectiveness is inferred here. -/
namespace CnLaw.Semantics.PiplIncident

inductive Occurrence where
  | absent | possible | actual
  deriving DecidableEq, Repr

structure Incident where
  disclosure : Occurrence
  tampering : Occurrence
  loss : Occurrence
  deriving Repr

def triggered (i : Incident) : Bool :=
  i.disclosure != .absent || i.tampering != .absent || i.loss != .absent

/-- The last two states both include the competent department's assessment
that harm is possible. Only the last includes exercise of its power. -/
inductive Department where
  | noFinding | possibleHarm | noticeRequired
  deriving DecidableEq, Repr

structure Facts where
  incident : Incident
  effectivePrevention : Bool
  department : Department
  deriving Repr

inductive Duty where
  | immediateRemedy | notifyDepartment | notifyIndividual
  deriving DecidableEq, Repr

def rule (d : Duty) : RulePair.Rule Facts Duty where
  applies f := triggered f.incident
  blocked f := d == .notifyIndividual && f.effectivePrevention &&
    f.department != .noticeRequired
  effect := d

def required (f : Facts) (d : Duty) : Bool := (rule d).active f

/-- Each component records substantive coverage of the corresponding matter. -/
structure Notice where
  informationKinds : Bool
  causes : Bool
  possibleHarms : Bool
  handlerRemedies : Bool
  individualMitigation : Bool
  handlerContact : Bool
  deriving Repr

def complete (n : Notice) : Bool :=
  (n.informationKinds && n.causes && n.possibleHarms) &&
  (n.handlerRemedies && n.individualMitigation) && n.handlerContact

structure Response where
  remediedImmediately : Bool
  toDepartment : Option Notice
  toIndividual : Option Notice
  deriving Repr

/-- Check only Article 57. A notice sent under this article is checked
even if the handler could have omitted it. -/
def passes (f : Facts) (r : Response) : Bool :=
  (!required f .immediateRemedy || r.remediedImmediately) &&
  (!required f .notifyDepartment || r.toDepartment.any complete) &&
  (!triggered f.incident ||
    r.toIndividual.elim (!required f .notifyIndividual) complete)

theorem trigger_iff (i : Incident) :
    triggered i = true ↔
      (i.disclosure = .possible ∨ i.disclosure = .actual) ∨
      (i.tampering = .possible ∨ i.tampering = .actual) ∨
      (i.loss = .possible ∨ i.loss = .actual) := by
  obtain ⟨d, t, l⟩ := i
  cases d <;> cases t <;> cases l <;> decide

theorem no_trigger (f : Facts) (h : triggered f.incident = false)
    (d : Duty) (r : Response) : required f d = false ∧ passes f r = true := by
  simp [passes, required, rule, RulePair.Rule.active, h]

theorem fixed_duties (f : Facts) :
    required f .immediateRemedy = triggered f.incident ∧
    required f .notifyDepartment = triggered f.incident := by
  simp [required, rule, RulePair.Rule.active]

theorem individual_iff (f : Facts) :
    required f .notifyIndividual = true ↔ triggered f.incident = true ∧
      (f.effectivePrevention = false ∨ f.department = .noticeRequired) := by
  simp [required, rule, RulePair.Rule.active]

theorem complete_iff (n : Notice) :
    complete n = true ↔
      (n.informationKinds = true ∧ n.causes = true ∧ n.possibleHarms = true) ∧
      (n.handlerRemedies = true ∧ n.individualMitigation = true) ∧
      n.handlerContact = true := by
  simp [complete, and_assoc]

theorem missing_department (f : Facts) (h : triggered f.incident = true)
    (immediate : Bool) (personal : Option Notice) :
    passes f ⟨immediate, none, personal⟩ = false := by
  simp [passes, (fixed_duties f).2, h]

theorem omission_iff (f : Facts) (h : triggered f.incident = true)
    (immediate : Bool) (department : Option Notice) :
    passes f ⟨immediate, department, none⟩ = true ↔
      immediate = true ∧ department.any complete = true ∧
      f.effectivePrevention = true ∧ f.department ≠ .noticeRequired := by
  simp [passes, required, RulePair.Rule.active, rule, h, and_assoc]

theorem both_notices_iff (f : Facts) (h : triggered f.incident = true)
    (immediate : Bool) (department : Option Notice) (personal : Notice) :
    passes f ⟨immediate, department, some personal⟩ = true ↔
      immediate = true ∧ department.any complete = true ∧ complete personal = true := by
  simp [passes, (fixed_duties f).1, (fixed_duties f).2, h, and_assoc]

/-- Exactly which previously passing responses cease to pass when the
department exercises its power after finding possible harm? -/
theorem order_changes_result_iff (i : Incident) (effective : Bool) (r : Response) :
    (passes ⟨i, effective, .possibleHarm⟩ r = true ∧
     passes ⟨i, effective, .noticeRequired⟩ r = false) ↔
    triggered i = true ∧ effective = true ∧ r.remediedImmediately = true ∧
      r.toDepartment.any complete = true ∧ r.toIndividual = none := by
  obtain ⟨b, dept, person⟩ := r
  cases person <;> cases h : triggered i <;>
    simp [passes, required, rule, RulePair.Rule.active, h, and_assoc] <;> grind

private def full : Notice := ⟨true, true, true, true, true, true⟩

example : passes ⟨⟨.possible, .absent, .absent⟩, true, .possibleHarm⟩
    ⟨true, some full, none⟩ = true := by decide

example : passes ⟨⟨.possible, .absent, .absent⟩, true, .noticeRequired⟩
    ⟨true, some full, none⟩ = false := by decide

example : passes ⟨⟨.possible, .absent, .absent⟩, true, .noticeRequired⟩
    ⟨true, some full, some full⟩ = true := by decide

end CnLaw.Semantics.PiplIncident
