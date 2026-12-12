import Std.Time.Date.PlainDate
import CnLaw.Semantics.Shared.LookupProvisionGenerated

/-! 沪府规〔2023〕18号第十八、二十八条。仅处理已确认适用上海城乡居保的制度内关系。
缴费期与已按规定领取待遇由外部核定。仅知尚未领取，不能推定处于缴费期。 -/

namespace CnLaw.Semantics.ShanghaiResidentPensionTransfer

inductive Stage where
  | contributing
  | lawfullyReceiving
  | other
  deriving DecidableEq, Repr

structure Facts where
  day : Std.Time.PlainDate
  stage : Stage
  hukouMoved : Bool
  needsInterprovincialTransfer : Bool

private def key (d : Std.Time.PlainDate) : Int :=
  d.year.toInt * 10000 + d.month.toInt * 100 + d.day.toInt

def inForce (d : Std.Time.PlainDate) : Prop :=
  20240501 ≤ key d ∧ key d < 20290501

instance (d : Std.Time.PlainDate) : Decidable (inForce d) :=
  inferInstanceAs (Decidable (_ ∧ _))

inductive Rule where
  | mayApplyAtDestination
  | noTransfer
  deriving DecidableEq, Repr

/-- 无结论与第二款明定不转移分开。第一款不自动办结。 -/
def rule (f : Facts) : Option Rule :=
  if inForce f.day then
    match f.stage with
    | .lawfullyReceiving => some .noTransfer
    | .contributing =>
      if f.hukouMoved && f.needsInterprovincialTransfer then some .mayApplyAtDestination else none
    | .other => none
  else none

theorem application_iff (f : Facts) :
    rule f = some .mayApplyAtDestination ↔ inForce f.day ∧ f.stage = .contributing ∧
      f.hukouMoved = true ∧ f.needsInterprovincialTransfer = true := by
  cases f with
  | mk d s m n => cases s <;> by_cases h : inForce d <;> simp [rule, h]

theorem noTransfer_iff (f : Facts) :
    rule f = some .noTransfer ↔ inForce f.day ∧ f.stage = .lawfullyReceiving := by
  cases f with
  | mk d s m n => cases s <;> by_cases h : inForce d <;> simp [rule, h]

theorem outside_iff (f : Facts) :
    rule f = none ↔ ¬ inForce f.day ∨ f.stage = .other ∨
      (f.stage = .contributing ∧ (f.hukouMoved = false ∨ f.needsInterprovincialTransfer = false)) := by
  cases f with
  | mk d s m n => cases s <;> cases m <;> by_cases h : inForce d <;> simp [rule, h]

structure Effect where
  lumpSumFen : Nat
  cumulativeYears : Nat
  deriving DecidableEq, Repr

/-- completed 指已在迁入地申请并办结。金额取结息后全部储存额，新增年限仅计迁入地
按当地规定继续参保缴费后核定的非重叠整年。none 不表示余额或年限归零。 -/
def effect (f : Facts) (completed : Bool) (balanceFen priorYears addedYears : Nat) : Option Effect :=
  if rule f = some .mayApplyAtDestination ∧ completed = true then
    some ⟨balanceFen, priorYears + addedYears⟩
  else none

theorem effect_iff (f : Facts) (done : Bool) (b y a : Nat) (e : Effect) :
    effect f done b y a = some e ↔
      (rule f = some .mayApplyAtDestination ∧ done = true) ∧
      e = ⟨b, y + a⟩ := by
  simp [effect, eq_comm (a := e)]

theorem noEffect_iff (f : Facts) (done : Bool) (b y a : Nat) :
    effect f done b y a = none ↔ rule f ≠ some .mayApplyAtDestination ∨ done = false := by
  by_cases h : rule f = some .mayApplyAtDestination <;> simp [effect, h]

theorem receiving_blocks (f : Facts) (h : f.stage = .lawfullyReceiving)
    (done : Bool) (b y a : Nat) : effect f done b y a = none := by
  apply (noEffect_iff ..).2
  left
  simp [application_iff, h]

theorem zero_and_one_fen (f : Facts) (h : rule f = some .mayApplyAtDestination) (y a : Nat) :
    effect f true 0 y a = some ⟨0, y + a⟩ ∧
    effect f true 1 y a = some ⟨1, y + a⟩ ∧
    effect f true 1 0 a = some ⟨1, a⟩ := by
  simp [effect, h]

def exampleMove : Facts := ⟨⟨2026, 12, 12, by decide⟩, .contributing, true, true⟩

theorem migration_example :
    effect exampleMove true 3_000_000 12 0 = some ⟨3_000_000, 12⟩ ∧
    effect exampleMove true 3_000_000 12 2 = some ⟨3_000_000, 14⟩ ∧
    rule { exampleMove with stage := .lawfullyReceiving } = some .noTransfer := by decide

theorem version_endpoints :
    ¬ inForce ⟨2024, 4, 30, by decide⟩ ∧ inForce ⟨2024, 5, 1, by decide⟩ ∧
    inForce ⟨2029, 4, 30, by decide⟩ ∧ ¬ inForce ⟨2029, 5, 1, by decide⟩ := by decide

theorem corpus_endpoints :
    [[1], [2]].all (fun path =>
      [⟨2024, 4, 30, by decide⟩, ⟨2024, 5, 1, by decide⟩,
       ⟨2029, 4, 30, by decide⟩, ⟨2029, 5, 1, by decide⟩].all
        (fun d => (CorpusPosition.pinAt "shanghai_resident_pension_measures"
          (key d).toNat ⟨18, 0⟩ path).isSome == decide (inForce d))) = true := by decide

end CnLaw.Semantics.ShanghaiResidentPensionTransfer
