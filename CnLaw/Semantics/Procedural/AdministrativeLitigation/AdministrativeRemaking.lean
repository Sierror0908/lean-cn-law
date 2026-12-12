import CnLaw.Kernel.RulePair

/-!
行政诉讼法（2017 年修正）第 70、71、96 条，法释〔2018〕1 号第 90 条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_ba3b20d736d14aeeb1ace665f0f51a21.html
https://www.court.gov.cn/zixun/xiangqing/80342.html

限已重作且相关事实均已查明的案件。比较结论由外部法律评价给出。
-/
namespace CnLaw.Semantics.AdministrativeRemaking

/-- 分别比较事实和理由。非同一不必然意味着主要部分有改变。 -/
inductive Basis where
  | same
  | otherDifference
  | principalChanged
  deriving DecidableEq, Repr

structure Comparison where
  ordered : Bool
  annulledForProcedure : Bool
  facts : Basis
  reasons : Basis
  substantiallySame : Bool
  deriving Repr

structure Review extends Comparison where
  sameResult : Bool
  deriving Repr

/-- 仅报告本条审查路径，不对新行为的整体合法性下结论。 -/
inductive Route where
  | outsideOrder
  | proceduralException
  | changedBasisSameResult
  | noRepetition
  | annulInWholeOrPartAndApply96
  deriving DecidableEq, Repr

def principalChange (r : Review) : Bool :=
  decide (r.facts = .principalChanged ∨ r.reasons = .principalChanged)

/-- 第 71 条和解释第 90 条第 2、3 款。程序例外看原撤销判决的理由。 -/
def prohibition : RulePair.Rule Review Route where
  applies r := r.ordered && decide (r.facts = .same ∧ r.reasons = .same) && r.substantiallySame
  blocked r := r.annulledForProcedure
  effect := .annulInWholeOrPartAndApply96

/-- 第 90 条第 1 款单列同结果的排除理由，不能倒推不同结果就不基本相同。 -/
def assess (r : Review) : Route :=
  if !r.ordered then .outsideOrder
  else if r.annulledForProcedure then .proceduralException
  else if r.sameResult && principalChange r then .changedBasisSameResult
  else if prohibition.active r then prohibition.effect
  else .noRepetition

theorem outside_iff (r : Review) :
    assess r = .outsideOrder ↔ r.ordered = false := by
  simp [assess, prohibition]
  grind

theorem procedure_iff (r : Review) :
    assess r = .proceduralException ↔ r.ordered = true ∧ r.annulledForProcedure = true := by
  simp [assess, prohibition]
  grind

theorem changed_iff (r : Review) :
    assess r = .changedBasisSameResult ↔
      r.ordered = true ∧ r.annulledForProcedure = false ∧ r.sameResult = true ∧
        (r.facts = .principalChanged ∨ r.reasons = .principalChanged) := by
  simp [assess, principalChange, prohibition]
  grind

/-- 充要条件中没有结果相同这一项。 -/
theorem remedy_iff (r : Review) :
    assess r = .annulInWholeOrPartAndApply96 ↔
      r.ordered = true ∧ r.annulledForProcedure = false ∧
      r.facts = .same ∧ r.reasons = .same ∧ r.substantiallySame = true := by
  simp [assess, principalChange, prohibition, RulePair.Rule.active]
  grind

theorem no_repetition_iff (r : Review) :
    assess r = .noRepetition ↔
      r.ordered = true ∧ r.annulledForProcedure = false ∧
      (r.sameResult = false ∨ principalChange r = false) ∧
      (r.facts ≠ .same ∨ r.reasons ≠ .same ∨ r.substantiallySame = false) := by
  simp [assess, prohibition, RulePair.Rule.active]
  grind

theorem result_invariant (r : Review) (a b : Bool) :
    assess { r with sameResult := a } = .annulInWholeOrPartAndApply96 ↔
    assess { r with sameResult := b } = .annulInWholeOrPartAndApply96 := by
  rw [remedy_iff, remedy_iff]

theorem either_change_excludes (r : Review)
    (h : r.facts = .principalChanged ∨ r.reasons = .principalChanged) :
    assess r ≠ .annulInWholeOrPartAndApply96 := by
  rw [Ne, remedy_iff]
  grind

/-- 单项罚款示例。除金额外处理结果的其他要素固定，文号不参与实质比较。 -/
structure Fine where
  documentNo : Nat
  fen : Nat

def reviewFine (r : Comparison) (old new : Fine) : Route :=
  assess ⟨r, decide (old.fen = new.fen)⟩

theorem renumber_invariant (r : Comparison) (old new : Fine) (n : Nat) :
    reviewFine r old { new with documentNo := n } = reviewFine r old new := by
  rfl

theorem fine_pair (amount i j : Nat) :
    reviewFine ⟨true, false, .same, .same, true⟩ ⟨i, amount⟩ ⟨j, amount⟩ =
      .annulInWholeOrPartAndApply96 ∧
    reviewFine ⟨true, false, .same, .principalChanged, true⟩ ⟨i, amount⟩ ⟨j, amount⟩ =
      .changedBasisSameResult := by
  simp [reviewFine, remedy_iff, changed_iff]

example := fine_pair 500000 1 2

end CnLaw.Semantics.AdministrativeRemaking
