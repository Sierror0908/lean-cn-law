/-!
《刑法》第二十二至二十四条（2023 年修正本）。限定单一故意犯罪的未完成形态。
阶段、停止原因和损害均为外部裁判认定。仅核对这三条提供的处罚依据。
-/
namespace CnLaw.Semantics.CriminalInchoate

/-- 预备阶段要求已有为犯罪准备工具或制造条件的行为，排除单纯犯意。 -/
inductive Stage where
  | preparing
  | executing
  deriving DecidableEq, Repr

/-- 对未得逞原因的综合认定。自动放弃与自动有效防止须发生在犯罪过程中。
混合原因无法判定、仅有防止尝试而效果未明等均用 unresolved。 -/
inductive Cause where
  | external
  | voluntaryAbandonment
  | voluntaryEffectivePrevention
  | unresolved
  deriving DecidableEq, Repr

inductive Form where
  | preparation
  | attempt
  | discontinuation
  deriving DecidableEq, Repr

def classify (stage : Stage) : Cause → Option Form
  | .external => some (match stage with
    | .preparing => .preparation
    | .executing => .attempt)
  | .voluntaryAbandonment | .voluntaryEffectivePrevention => some .discontinuation
  | .unresolved => none

inductive Relief where
  | lighter
  | mitigated
  | exempt
  deriving DecidableEq, Repr

/-- 可以比照既遂犯选择所列从宽措施，或应当采取指定措施。none 表示待核。 -/
inductive Rule where
  | mayCompare (options : List Relief)
  | must (outcome : Relief)
  deriving DecidableEq, Repr

def rule (stage : Stage) (cause : Cause) (harm : Option Bool) : Option Rule :=
  match classify stage cause with
  | some .preparation => some (.mayCompare [.lighter, .mitigated, .exempt])
  | some .attempt => some (.mayCompare [.lighter, .mitigated])
  | some .discontinuation => harm.map fun h => .must (if h then .mitigated else .exempt)
  | none => none

theorem preparation_iff (s : Stage) (c : Cause) :
    classify s c = some .preparation ↔ s = .preparing ∧ c = .external := by
  cases s <;> cases c <;> decide

theorem attempt_iff (s : Stage) (c : Cause) :
    classify s c = some .attempt ↔ s = .executing ∧ c = .external := by
  cases s <;> cases c <;> decide

theorem discontinuation_iff (s : Stage) (c : Cause) :
    classify s c = some .discontinuation ↔
      c = .voluntaryAbandonment ∨ c = .voluntaryEffectivePrevention := by
  cases s <;> cases c <;> decide

theorem unresolved_iff (s : Stage) (c : Cause) :
    classify s c = none ↔ c = .unresolved := by
  cases s <;> cases c <;> decide

/-- 对任意候选从宽措施，免除只在预备犯的可选清单中。 -/
theorem optional_relief_iff (s : Stage) (c : Cause) (harm : Option Bool) (r : Relief) :
    (∃ options, rule s c harm = some (.mayCompare options) ∧ r ∈ options) ↔
      c = .external ∧ (s = .preparing ∨ r ≠ .exempt) := by
  cases s <;> cases c <;> cases harm <;> cases r <;> simp [rule, classify]

theorem mandatory_relief_iff (s : Stage) (c : Cause) (harm : Option Bool) (r : Relief) :
    rule s c harm = some (.must r) ↔
      classify s c = some .discontinuation ∧
        ((harm = some false ∧ r = .exempt) ∨ (harm = some true ∧ r = .mitigated)) := by
  unfold rule
  split <;> simp_all
  cases harm with
  | none => simp
  | some h => cases h <;> simp [eq_comm]

theorem pending_iff (s : Stage) (c : Cause) (harm : Option Bool) :
    rule s c harm = none ↔
      c = .unresolved ∨ (classify s c = some .discontinuation ∧ harm = none) := by
  cases s <;> cases c <;> cases harm <;> simp [rule, classify]

theorem harm_changes_rule_iff (s : Stage) (c : Cause) :
    rule s c (some false) ≠ rule s c (some true) ↔
      classify s c = some .discontinuation := by
  cases s <;> cases c <;> decide

theorem discontinuation_rules {s : Stage} {c : Cause}
    (h : classify s c = some .discontinuation) :
    rule s c (some false) = some (.must .exempt) ∧
    rule s c (some true) = some (.must .mitigated) ∧ rule s c none = none := by
  simp [rule, h]

example : rule .executing .voluntaryEffectivePrevention (some false) = some (.must .exempt) ∧
    rule .executing .voluntaryEffectivePrevention (some true) = some (.must .mitigated) := by decide

end CnLaw.Semantics.CriminalInchoate
