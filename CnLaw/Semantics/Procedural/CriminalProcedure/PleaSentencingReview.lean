import CnLaw.Kernel.Norm

/-!
刑诉法第201条、刑诉法解释第353条第1款、第354条。
论域限一审普通程序中已有量刑建议的认罪认罚案件。输入均为已核实判断。
-/
namespace CnLaw.Semantics.PleaSentencingReview

structure Exceptions where
  noCrime : Bool
  noLiabilityToPursue : Bool
  involuntary : Bool
  deniesChargedFacts : Bool
  differentOffence : Bool
  otherFairTrialRisk : Bool

def Exceptions.any (e : Exceptions) : Bool :=
  e.noCrime || e.noLiabilityToPursue || e.involuntary || e.deniesChargedFacts ||
    e.differentOffence || e.otherFairTrialRisk

structure Review where
  /-- 法院依解释第354条综合审查原建议的结论。 -/
  manifestlyImproper : Bool
  defendantObjects : Bool
  counselObjects : Bool

inductive Route where
  | exception
  | generallyAdoptChargeAndRecommendation
  | adjustmentAvailable
  deriving DecidableEq, Repr

/-- 例外优先仅界定本模型的后续推理范围，不推断例外案件禁止调整。 -/
def route (e : Exceptions) (r : Review) : Route :=
  if e.any then .exception
  else if r.manifestlyImproper || r.defendantObjects || r.counselObjects then
    .adjustmentAvailable
  else .generallyAdoptChargeAndRecommendation

def clear (e : Exceptions) : Prop :=
  e.noCrime = false ∧ e.noLiabilityToPursue = false ∧ e.involuntary = false ∧
  e.deniesChargedFacts = false ∧ e.differentOffence = false ∧ e.otherFairTrialRisk = false

private theorem branch_eq {α : Type} (p : Prop) [Decidable p] (x y z : α) :
    (if p then x else y) = z ↔ (p ∧ x = z) ∨ (¬p ∧ y = z) := by
  by_cases h : p <;> simp [h]

theorem exception_iff (e : Exceptions) (r : Review) :
    route e r = .exception ↔
      e.noCrime ∨ e.noLiabilityToPursue ∨ e.involuntary ∨ e.deniesChargedFacts ∨
      e.differentOffence ∨ e.otherFairTrialRisk := by
  simp [route, branch_eq, Exceptions.any, or_assoc]
  grind

theorem general_adoption_iff (e : Exceptions) (r : Review) :
    route e r = .generallyAdoptChargeAndRecommendation ↔
      clear e ∧ r.manifestlyImproper = false ∧ r.defendantObjects = false ∧
        r.counselObjects = false := by
  simp [route, branch_eq, Exceptions.any, clear, and_assoc]

/-- 只刻画第201条第2款第一句的授权，不代替通知后的具体审查。 -/
def adjustmentNorm (e : Exceptions) (r : Review) : Option NKind :=
  if route e r = .adjustmentAvailable then some .permission else none

theorem permission_iff (e : Exceptions) (r : Review) :
    adjustmentNorm e r = some .permission ↔
      clear e ∧ (r.manifestlyImproper ∨ r.defendantObjects ∨ r.counselObjects) := by
  simp [adjustmentNorm, route, branch_eq, Exceptions.any, clear, and_assoc, or_assoc]
  grind

theorem no_adjustment_inference_iff (e : Exceptions) (r : Review) :
    adjustmentNorm e r = none ↔ route e r ≠ .adjustmentAvailable := by
  simp [adjustmentNorm]

theorem no_automatic_duty (e : Exceptions) (r : Review) :
    adjustmentNorm e r ≠ some .duty := by
  unfold adjustmentNorm
  split <;> decide

/-- 已完成的检方回应。只有调整后才有对新建议的独立审查结论。 -/
inductive Response where
  | unchanged
  | revised (stillManifestlyImproper : Bool)
  deriving DecidableEq, Repr

inductive Result where
  | outsideAdjustment
  | judgeAccordingToLaw
  | noFallbackUnderParagraphTwo
  deriving DecidableEq, Repr

def resolve (e : Exceptions) (r : Review) (a : Response) : Result :=
  if route e r = .adjustmentAvailable then
    match a with
    | .unchanged | .revised true => .judgeAccordingToLaw
    | .revised false => .noFallbackUnderParagraphTwo
  else .outsideAdjustment

theorem judgment_iff (e : Exceptions) (r : Review) (a : Response) :
    resolve e r a = .judgeAccordingToLaw ↔
      clear e ∧ (r.manifestlyImproper ∨ r.defendantObjects ∨ r.counselObjects) ∧
      (a = .unchanged ∨ a = .revised true) := by
  rw [← and_assoc, ← permission_iff]
  match a with
  | .unchanged | .revised true | .revised false =>
    by_cases h : route e r = .adjustmentAvailable <;> simp [resolve, adjustmentNorm, h]

theorem revision_boundary (e : Exceptions) (r : Review) (a : Response) :
    resolve e r a = .noFallbackUnderParagraphTwo ↔
      adjustmentNorm e r = some .permission ∧ a = .revised false := by
  match a with
  | .unchanged | .revised true | .revised false =>
    by_cases h : route e r = .adjustmentAvailable <;> simp [resolve, adjustmentNorm, h]

theorem outside_iff (e : Exceptions) (r : Review) (a : Response) :
    resolve e r a = .outsideAdjustment ↔ adjustmentNorm e r = none := by
  match a with
  | .unchanged | .revised true | .revised false =>
    by_cases h : route e r = .adjustmentAvailable <;> simp [resolve, adjustmentNorm, h]

theorem counsel_alone (e : Exceptions) (h : clear e) :
    e.deniesChargedFacts = false ∧
    adjustmentNorm e ⟨false, false, true⟩ = some .permission ∧
    resolve e ⟨false, false, true⟩ .unchanged = .judgeAccordingToLaw := by
  simp [permission_iff, judgment_iff, h, h.2.2.2.1]

def demoOutput : IO Unit := do
  let e : Exceptions := ⟨false, false, false, false, false, false⟩
  let r : Review := ⟨false, false, true⟩
  IO.println s!"刑诉法第201条（一审普通程序认罪认罚案件）：被告人认可事实，仅辩护人反对一年建议。{repr (adjustmentNorm e r)}，未调时 {repr (resolve e r .unchanged)}"

end CnLaw.Semantics.PleaSentencingReview
