import Init

/-!
《中华人民共和国公司法》（2023 年修订，2024-07-01 施行）第 191、192 条。
见 corpus/company_law.md。以各条适用及事实已认定为前提，身份以同一公司为准。
行为编号在该公司内唯一。每次核对一个行为和一条候选指示。
-/

namespace CnLaw.Semantics.CompanyDutyLiability

inductive Role where
  | director | seniorManager | other
  deriving DecidableEq, Repr

inductive Fault where
  | none | ordinary | gross | intentional
  deriving DecidableEq, Repr

structure Conduct where
  actor : Nat
  act : Nat
  role : Role
  deriving Repr

structure ExternalHarm where
  onDuty : Bool
  causedHarmToAnother : Bool
  fault : Fault
  deriving Repr

/-- 只列明本条要求赔偿的主体，不推定两者之间的责任形态。 -/
structure Compensation where
  company : Bool
  individual : Bool
  deriving DecidableEq, Repr

def art191 (c : Conduct) (h : ExternalHarm) : Compensation :=
  let covered := c.role != .other && h.onDuty && h.causedHarmToAnother
  ⟨covered, covered && (h.fault == .intentional || h.fault == .gross)⟩

theorem company_iff (c : Conduct) (h : ExternalHarm) :
    (art191 c h).company = true ↔
      (c.role = .director ∨ c.role = .seniorManager) ∧ h.onDuty ∧ h.causedHarmToAnother := by
  unfold art191
  cases c.role <;> simp

theorem individual_iff (c : Conduct) (h : ExternalHarm) :
    (art191 c h).individual = true ↔
      (art191 c h).company = true ∧ (h.fault = .intentional ∨ h.fault = .gross) := by
  simp [art191]

/-- 即使把已触发个人赔偿的过错改为任意等级，公司仍须赔偿。 -/
theorem company_persists (c : Conduct) (h : ExternalHarm) (f : Fault)
    (hp : (art191 c h).individual = true) :
    (art191 c { h with fault := f }).company = true :=
  ((individual_iff c h).mp hp).1

theorem ordinary_to_gross (c : Conduct) (h : ExternalHarm)
    (hc : (art191 c h).company = true) :
    art191 c { h with fault := .ordinary } = ⟨true, false⟩ ∧
    art191 c { h with fault := .gross } = ⟨true, true⟩ := by
  unfold art191 at *
  simp_all

structure Direction where
  issuer : Nat
  controllingShareholder : Bool
  actualController : Bool
  issued : Bool
  recipient : Nat
  directedAct : Nat
  deriving Repr

/-- 所核行为损害的利益，两项可并存。 -/
structure Interests where
  company : Bool
  shareholder : Bool
  deriving Repr

/-- 主体编号统一。排除同一主体重复配对，按指示人、行为人顺序返回。 -/
def art192 (c : Conduct) (d : Direction) (i : Interests) : Option (Nat × Nat) :=
  if c.role != .other && (d.controllingShareholder || d.actualController) &&
      d.issued && d.issuer != c.actor && d.recipient == c.actor && d.directedAct == c.act &&
      (i.company || i.shareholder) then some (d.issuer, c.actor)
  else none

theorem joint_iff (c : Conduct) (d : Direction) (i : Interests) (x y : Nat) :
    art192 c d i = some (x, y) ↔
      (c.role = .director ∨ c.role = .seniorManager) ∧
      (d.controllingShareholder ∨ d.actualController) ∧ d.issued ∧
      d.issuer ≠ c.actor ∧ d.recipient = c.actor ∧ d.directedAct = c.act ∧
      (i.company ∨ i.shareholder) ∧ d.issuer = x ∧ c.actor = y := by
  have hr : (c.role != .other) = true ↔ c.role = .director ∨ c.role = .seniorManager := by
    cases c.role <;> decide
  unfold art192
  split <;> simp_all only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.some.injEq, Prod.mk.injEq] <;> grind

theorem mismatched_direction (c : Conduct) (d : Direction) (i : Interests)
    (hm : d.issuer = c.actor ∨ d.recipient ≠ c.actor ∨ d.directedAct ≠ c.act) :
    art192 c d i = none := by
  cases h : art192 c d i with
  | none => rfl
  | some p =>
    obtain ⟨x, y⟩ := p
    have facts := (joint_iff c d i x y).mp h
    grind

/-- 即便有指示，单有客户损失也不能从第 192 条推出连带。 -/
theorem customer_only (actor act : Nat) (d : Direction) :
    let c : Conduct := ⟨actor, act, .director⟩
    art191 c ⟨true, true, .ordinary⟩ = ⟨true, false⟩ ∧
    art191 c ⟨true, true, .gross⟩ = ⟨true, true⟩ ∧
    art192 c d ⟨false, false⟩ = none := by
  simp [art191, art192]

example : art192 ⟨7, 42, .seniorManager⟩ ⟨9, false, true, true, 7, 42⟩
    ⟨false, true⟩ = some (9, 7) := by decide

end CnLaw.Semantics.CompanyDutyLiability
