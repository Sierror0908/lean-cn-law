import CnLaw.Kernel.Norm

/-! Ordinary first-instance cases under CPL art. 148(1) and SPC Interpretation
arts. 238–239. Facts are externally established at the plaintiff's application.
The court's actual ruling is independent of the two express grounds for refusal. -/
namespace CnLaw.Semantics.CounterclaimWithdrawal

structure Facts where
  ordinaryFirstInstance : Bool
  counterclaimAcceptedAndPending : Bool
  plaintiffAppliedBeforeJudgment : Bool
  violationRequiresHandling : Bool
  afterDebate : Bool
  defendantObjects : Bool
  deriving Repr

inductive Ground where
  | violation | postDebateObjection
  deriving DecidableEq, Repr

/-- Art. 238 concerns the main application here. Both grounds can coexist. -/
def refusalGrounds (f : Facts) : List Ground :=
  (if f.violationRequiresHandling then [.violation] else []) ++
  (if f.afterDebate && f.defendantObjects then [.postDebateObjection] else [])

/-- Only after leave on the main claim do we track a separate, timely request
by the defendant. Special rules affecting that request require separate review. -/
inductive Stage where
  | awaitingRuling
  | refused
  | granted (counterWithdrawalRequested : Bool)
  deriving DecidableEq, Repr

inductive Action where
  | ruleOnMain | noPostGrantInference | hearCounterclaim | allowCounterWithdrawal
  deriving DecidableEq, Repr

structure Review where
  grounds : List Ground
  action : Action
  deriving DecidableEq, Repr

def review (f : Facts) (s : Stage) : Option Review :=
  if f.ordinaryFirstInstance && f.counterclaimAcceptedAndPending &&
      f.plaintiffAppliedBeforeJudgment then
    some ⟨refusalGrounds f, match s with
      | .awaitingRuling => .ruleOnMain
      | .refused => .noPostGrantInference
      | .granted false => .hearCounterclaim
      | .granted true => .allowCounterWithdrawal⟩
  else none

/-- Classify the next action, independently of any grounds for refusal. -/
def modality (r : Review) : Option NKind :=
  match r.action with
  | .ruleOnMain => some .procedure
  | .noPostGrantInference => none
  | .hearCounterclaim | .allowCounterWithdrawal => some .duty

/-- Only the express permission in art. 238, while a ruling is pending. -/
def refusalPermission (r : Review) : Option NKind :=
  if r.action == .ruleOnMain && !r.grounds.isEmpty then some .permission else none

theorem review_boundaries (r : Review) :
    (modality r = none ↔ r.action = .noPostGrantInference) ∧
    (modality r = some .procedure ↔ r.action = .ruleOnMain) ∧
    (refusalPermission r = none ↔ r.action ≠ .ruleOnMain ∨ r.grounds = []) := by
  obtain ⟨gs, a⟩ := r
  cases a <;> cases gs <;> simp [modality, refusalPermission]

theorem outside_iff (f : Facts) (s : Stage) :
    review f s = none ↔ f.ordinaryFirstInstance = false ∨
      f.counterclaimAcceptedAndPending = false ∨ f.plaintiffAppliedBeforeJudgment = false := by
  cases h : f.ordinaryFirstInstance <;> cases k : f.counterclaimAcceptedAndPending <;> simp [review, h, k]

theorem ground_iff (f : Facts) (g : Ground) :
    g ∈ refusalGrounds f ↔
      (g = .violation ∧ f.violationRequiresHandling = true) ∨
      (g = .postDebateObjection ∧ f.afterDebate = true ∧ f.defendantObjects = true) := by
  cases g <;> simp [refusalGrounds] <;> split <;> split <;> simp_all

theorem no_ground_iff (f : Facts) :
    refusalGrounds f = [] ↔ f.violationRequiresHandling = false ∧
      (f.afterDebate = false ∨ f.defendantObjects = false) := by
  cases h : f.afterDebate <;> simp [refusalGrounds, h]

theorem action_iff (f : Facts) (s : Stage) (a : Action) :
    (review f s).map Review.action = some a ↔
      (f.ordinaryFirstInstance = true ∧ f.counterclaimAcceptedAndPending = true ∧
       f.plaintiffAppliedBeforeJudgment = true) ∧
      ((s = .awaitingRuling ∧ a = .ruleOnMain) ∨
       (s = .refused ∧ a = .noPostGrantInference) ∨
       (s = .granted false ∧ a = .hearCounterclaim) ∨
       (s = .granted true ∧ a = .allowCounterWithdrawal)) := by
  unfold review
  split <;> cases s with
  | granted b => cases b <;> simp [and_assoc] <;> grind
  | _ => simp [and_assoc] <;> grind

theorem permission_iff (f : Facts) (s : Stage) :
    (review f s).bind refusalPermission = some .permission ↔
      f.ordinaryFirstInstance = true ∧ f.counterclaimAcceptedAndPending = true ∧
      f.plaintiffAppliedBeforeJudgment = true ∧ s = .awaitingRuling ∧
      (f.violationRequiresHandling = true ∨
        (f.afterDebate = true ∧ f.defendantObjects = true)) := by
  unfold review
  split <;> cases s with
  | granted b => cases b <;> simp [refusalPermission] <;> grind
  | _ => simp [refusalPermission, no_ground_iff] <;> grind

/-- Every in-scope review, even with no express ground or with both, admits
the two successive duties under art. 239 with the same art. 238 record. -/
theorem successive_duties (f : Facts) (s : Stage) (r : Review) (h : review f s = some r) :
    review f (.granted false) = some ⟨r.grounds, .hearCounterclaim⟩ ∧
    review f (.granted true) = some ⟨r.grounds, .allowCounterWithdrawal⟩ ∧
    ((review f s).bind modality = some .duty ↔
    s = .granted false ∨ s = .granted true) := by
  unfold review at *
  split at h
  · cases h
    cases s with
    | granted b => cases b <;> simp_all [modality]
    | _ => simp_all [modality]
  · contradiction

/-- The opposition concerns the main claim. It does not withdraw the counterclaim. -/
theorem objection_sequence (violation : Bool) :
    let f : Facts := ⟨true, true, true, violation, true, true⟩
    (review f .awaitingRuling).bind refusalPermission = some .permission ∧
    (review f (.granted false)).map Review.action = some .hearCounterclaim ∧
    (review f (.granted true)).map Review.action = some .allowCounterWithdrawal := by
  simp only [permission_iff, action_iff]
  simp

end CnLaw.Semantics.CounterclaimWithdrawal
