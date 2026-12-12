import CnLaw.Kernel.Basic

/-!
《事业单位工作人员处分规定》（人社部发〔2023〕58号）第32、36至38条。
https://zsgx.mohrss.gov.cn/zsgx/htmlDocument/2024-01-10/detail_49961.html
限已按第2、42条确认适用本规定的非管理人员。期满与纠错是不同事件。
-/
namespace CnLaw.Semantics.InstitutionDisciplinePay

/-- 第32条第二款的最后一种执行方式仍属降低岗位等级处分。 -/
inductive Sanction
  | warning | demerit | demotion | payStepCutWhenNoGrade | dismissal
  deriving DecidableEq, Repr

/-- 解除后一般按国家规定执行，另标出不恢复的项目。 -/
inductive Release
  | notTriggered | generalRules | noFormerPostGradeOrPay | noFormerPayStep
  deriving DecidableEq, Repr

/-- 期满由实际执行期限确定。悔改和再犯均指受处分期间。 -/
def expiry (s : Sanction) (expired repented furtherMisconduct : Bool) : Release :=
  if expired && repented && !furtherMisconduct then
    match s with
    | .dismissal => .notTriggered
    | .warning | .demerit => .generalRules
    | .demotion => .noFormerPostGradeOrPay
    | .payStepCutWhenNoGrade => .noFormerPayStep
  else .notTriggered

theorem release_iff (s : Sanction) (e r m : Bool) :
    expiry s e r m ≠ .notTriggered ↔
      s ≠ .dismissal ∧ e = true ∧ r = true ∧ m = false := by
  cases s <;> cases e <;> cases r <;> cases m <;> decide

theorem release_effects (e r m : Bool) (h : e = true ∧ r = true ∧ m = false) :
    expiry .warning e r m = .generalRules ∧
    expiry .demerit e r m = .generalRules ∧
    expiry .demotion e r m = .noFormerPostGradeOrPay ∧
    expiry .payStepCutWhenNoGrade e r m = .noFormerPayStep := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  decide

/-- 复核、申诉中查明的事由。第36条第一项按一个完整法定事由输入。 -/
structure Findings where
  unclearFactsInsufficientEvidence : Bool
  procedureViolated : Bool
  fairnessAffected : Bool
  excessOrAbuseOfPower : Bool
  wrongLawRegulationOrRule : Bool
  circumstancesMisjudged : Bool
  improperSanction : Bool

/-- 第36条：撤销后重新作出决定或责令原单位重作。 -/
def mustRevokeAndRedecide (f : Findings) : Bool :=
  f.unclearFactsInsufficientEvidence || (f.procedureViolated && f.fairnessAffected) ||
    f.excessOrAbuseOfPower

/-- 第37条：变更或责令原单位变更。两条分别检验，不推定竞合顺序。 -/
def mustChange (f : Findings) : Bool :=
  f.wrongLawRegulationOrRule || f.circumstancesMisjudged || f.improperSanction

theorem revocation_iff (f : Findings) :
    mustRevokeAndRedecide f = true ↔
      f.unclearFactsInsufficientEvidence = true ∨
      (f.procedureViolated = true ∧ f.fairnessAffected = true) ∨
      f.excessOrAbuseOfPower = true := by
  simp [mustRevokeAndRedecide, or_assoc]

theorem change_iff (f : Findings) :
    mustChange f = true ↔ f.wrongLawRegulationOrRule = true ∨
      f.circumstancesMisjudged = true ∨ f.improperSanction = true := by
  simp [mustChange, or_assoc]

/-- 第38条按已发生的结果判断。减轻是变更的一种。 -/
inductive Outcome
  | unchanged | changedWithoutReduction | reduced | revoked
  deriving DecidableEq, Repr

inductive Treatment
  | noAdjustmentOrRestoration | adjustAsRequired | restoreCorresponding
  deriving DecidableEq, Repr

/-- needed 指该结果下是否需要调整或恢复。恢复包含相应岗位、职员等级、
工资待遇及原处分决定公布范围内的名誉恢复。 -/
def treatment (o : Outcome) (needed : Bool) : Treatment :=
  if needed then
    match o with
    | .unchanged => .noAdjustmentOrRestoration
    | .changedWithoutReduction | .reduced => .adjustAsRequired
    | .revoked => .restoreCorresponding
  else .noAdjustmentOrRestoration

/-- 已核定的应补工资损失（分）。零表示本款未触发正额补偿。 -/
def compensationFen (o : Outcome) (lossFen : Nat) : Nat :=
  match o with
  | .revoked | .reduced => lossFen
  | .unchanged | .changedWithoutReduction => 0

theorem treatment_iff (o : Outcome) (n : Bool) :
    (treatment o n = .restoreCorresponding ↔ o = .revoked ∧ n = true) ∧
    (treatment o n = .adjustAsRequired ↔
      (o = .changedWithoutReduction ∨ o = .reduced) ∧ n = true) ∧
    (treatment o n = .noAdjustmentOrRestoration ↔ o = .unchanged ∨ n = false) := by
  cases o <;> cases n <;> decide

theorem compensation_exact (o : Outcome) (loss : Nat) :
    compensationFen o loss = (if o = .revoked ∨ o = .reduced then loss else 0) := by
  cases o <;> rfl

/-- 第38条两款独立。无需调整或恢复时，撤销、减轻仍须补偿工资损失。 -/
theorem compensation_without_adjustment (o : Outcome) (loss : Nat)
    (h : o = .revoked ∨ o = .reduced) :
    treatment o false = .noAdjustmentOrRestoration ∧ compensationFen o loss = loss := by
  exact ⟨rfl, (compensation_exact o loss).trans (ite_eq_left h)⟩

theorem compensation_positive_iff (o : Outcome) (loss : Nat) :
    0 < compensationFen o loss ↔ (o = .revoked ∨ o = .reduced) ∧ 0 < loss := by
  cases o <;> simp [compensationFen]

theorem compensation_zero_iff (o : Outcome) (loss : Nat) :
    compensationFen o loss = 0 ↔
      loss = 0 ∨ o = .unchanged ∨ o = .changedWithoutReduction := by
  cases o <;> simp [compensationFen]

/-- 同一降岗处分，单凭解除与后来实际撤销的后果分列。 -/
theorem demotion_review (f : Findings) (h : f.unclearFactsInsufficientEvidence = true)
    (loss : Nat) :
    expiry .demotion true true false = .noFormerPostGradeOrPay ∧
    mustRevokeAndRedecide f = true ∧
    treatment .revoked true = .restoreCorresponding ∧
    compensationFen .revoked loss = loss := by
  exact ⟨rfl, (revocation_iff f).mpr (.inl h), rfl, rfl⟩

example : compensationFen .revoked (6000 * 100) = 600000 := rfl

def demoOutput : IO Unit := do
  IO.println s!"事业单位降岗处分期满解除（符合条件） {repr (expiry .demotion true true false)}"
  IO.println s!"撤销且需恢复待遇 {repr (treatment .revoked true)}，核定损失6000元，应补偿{compensationFen .revoked 600000}分"

end CnLaw.Semantics.InstitutionDisciplinePay
