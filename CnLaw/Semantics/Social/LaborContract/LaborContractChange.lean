import CnLaw.Generated.Social.LaborContractLaw
import CnLaw.Generated.Social.LaborDisputeInterp1
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 劳动合同法（2012 年修正）第 35 条第 1 款与劳动争议解释（一）第 43 条。
书面要求与法院对特定无效理由的处理分别判断。 -/

namespace CnLaw.Semantics.LaborContractChange

def writingSource := TextPosition.ofPath? Generated.corpusDigest?
  Generated.LaborContractLaw.sec_35 [1]

def objectionSource := TextPosition.ofPath? Generated.corpusDigest?
  Generated.LaborDisputeInterp1.sec_43 [1]

theorem sources_exist : writingSource.isSome = true ∧ objectionSource.isSome = true := by
  decide

inductive Form where
  | written
  | oral
  | otherUnwritten
  deriving DecidableEq, Repr

/-- 只核对第 35 条第 1 款的书面形式，不判断合意或文本交付。 -/
def meetsWritingRequirement (form : Option Form) : Option Bool :=
  form.map (· == Form.written)

theorem writing_iff (form : Option Form) :
    (meetsWritingRequirement form = none ↔ form = none) ∧
    (meetsWritingRequirement form = some true ↔ form = some .written) ∧
    (meetsWritingRequirement form = some false ↔
      form = some .oral ∨ form = some .otherUnwritten) := by
  cases form with
  | none => decide
  | some f => cases f <;> decide

/-- 实际履行期间相对一个月的比较由外部核定。未履行计入 lt，事实不明用 none。
合法性与公序良俗均须独立核实。异议字段仅指以缺少书面形式主张变更无效这一理由。 -/
structure Facts where
  agreed : Option Bool
  form : Option Form
  performance : Option Ordering
  compliesWithLaws : Option Bool
  compliesWithRegulations : Option Bool
  respectsPublicOrderAndMorals : Option Bool
  writingObjection : Option Bool

inductive Outcome where
  | pending
  | notTriggered
  | objectionUnsupported
  deriving DecidableEq, Repr

abbrev Facts.Missing (f : Facts) : Prop :=
  f.agreed = none ∨ f.form = none ∨ f.performance = none ∨
  f.compliesWithLaws = none ∨ f.compliesWithRegulations = none ∨
  f.respectsPublicOrderAndMorals = none ∨ f.writingObjection = none

/-- 第 43 条只处理书面形式异议。未触发时不反推该异议成立。 -/
def assess (f : Facts) : Outcome :=
  if f.Missing then .pending
  else if f.agreed = some true ∧ f.form = some .oral ∧ f.performance = some .gt ∧
      f.compliesWithLaws = some true ∧ f.compliesWithRegulations = some true ∧
      f.respectsPublicOrderAndMorals = some true ∧ f.writingObjection = some true
    then .objectionUnsupported
    else .notTriggered

theorem pending_iff (f : Facts) : assess f = .pending ↔ f.Missing := by
  unfold assess
  grind

theorem unsupported_iff (f : Facts) :
    assess f = .objectionUnsupported ↔
      f.agreed = some true ∧ f.form = some .oral ∧ f.performance = some .gt ∧
      f.compliesWithLaws = some true ∧ f.compliesWithRegulations = some true ∧
      f.respectsPublicOrderAndMorals = some true ∧ f.writingObjection = some true := by
  grind [assess]

theorem not_triggered_iff (f : Facts) :
    assess f = .notTriggered ↔ ¬ f.Missing ∧
      (f.agreed ≠ some true ∨ f.form ≠ some .oral ∨ f.performance ≠ some .gt ∨
       f.compliesWithLaws ≠ some true ∨ f.compliesWithRegulations ≠ some true ∨
       f.respectsPublicOrderAndMorals ≠ some true ∨ f.writingObjection ≠ some true) := by
  grind [assess]

theorem at_most_one_month (f : Facts) (known : ¬ f.Missing)
    (duration : f.performance = some .lt ∨ f.performance = some .eq) :
    assess f = .notTriggered := by
  apply (not_triggered_iff f).mpr
  refine ⟨known, .inr (.inr (.inl ?_))⟩
  rcases duration with h | h <;> simp [h]

/-- 双方合意口头调岗，内容合规，仅争执书面形式。两个参数分别是履行观察日与已核定的满月日序号。 -/
def jobChange (observed m : Nat) : Facts :=
  ⟨some true, some .oral, some (compare observed m), some true, some true, some true, some true⟩

theorem job_change_boundary (m extra : Nat) :
    meetsWritingRequirement (jobChange m m).form = some false ∧
    assess (jobChange m m) = .notTriggered ∧
    meetsWritingRequirement (jobChange (m + (extra + 1)) m).form = some false ∧
    assess (jobChange (m + (extra + 1)) m) = .objectionUnsupported := by
  have later : compare (m + (extra + 1)) m = .gt := by
    exact Nat.compare_eq_gt.mpr (by omega)
  simp [jobChange, assess, Facts.Missing, later, meetsWritingRequirement]

example (m : Nat) : assess (jobChange (m + 1) m) = .objectionUnsupported :=
  (job_change_boundary m 0).2.2.2

example (m : Nat) : assess { jobChange m m with performance := none } = .pending := by
  exact (pending_iff _).mpr (.inr (.inr (.inl rfl)))

end CnLaw.Semantics.LaborContractChange
