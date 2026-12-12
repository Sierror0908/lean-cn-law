import CnLaw.Kernel.RulePair

/-!
《中华人民共和国行政处罚法》（2021 年修订，2021-07-15 施行）第 57 条第 2 款、第 58 条。
见 corpus/administrative_penalty_law/第057条.md、第058条.md。
限定普通程序调查终结后拟给予行政处罚。只检查两项决定程序，不判定处罚整体合法性。
-/
namespace CnLaw.Semantics.AdministrativePenaltyReview

open CnLaw.RulePair

/-- 重大性、复杂性、直接关系及法律法规的适用均由外部认定。 -/
structure Facts where
  complexCircumstances : Bool
  majorViolation : Bool
  majorPublicInterest : Bool
  directMajorPartyInterest : Bool
  directMajorThirdPartyInterest : Bool
  hearingCompleted : Bool
  difficultAndComplexCase : Bool
  multipleLegalRelations : Bool
  otherLawOrRegulation : Bool
  deriving Repr

inductive Duty where
  | collectiveDecision
  | legalReview
  deriving Repr

/-- 第 57 条第 2 款。两项程序在本范围内互不排除。 -/
def collective : Rule Facts Duty where
  applies f := f.complexCircumstances || f.majorViolation
  blocked _ := false
  effect := .collectiveDecision

/-- 第 58 条第 1 款，按项次排列。经过听证不同于有权要求听证。 -/
def review : Rule Facts Duty where
  applies f := f.majorPublicInterest ||
    ((f.directMajorPartyInterest || f.directMajorThirdPartyInterest) && f.hearingCompleted) ||
    (f.difficultAndComplexCase && f.multipleLegalRelations) ||
    f.otherLawOrRegulation
  blocked _ := false
  effect := .legalReview

/-- 截至负责人作决定前，从事行政处罚决定法制审核的人员所作审核的状态。 -/
inductive ReviewStatus where
  | unreviewed
  | failed
  | passed
  deriving DecidableEq, Repr

/-- collectiveMet 表示由行政机关负责人集体讨论决定。 -/
def proceduresMet (f : Facts) (collectiveMet : Bool) (s : ReviewStatus) : Bool :=
  (!collective.active f || collectiveMet) && (!review.active f || decide (s = .passed))

/-- 第 58 条第 2 款独立核验。资格事实指通过国家统一法律职业资格考试取得法律职业资格。 -/
def qualificationMet (firstTime qualifiedByExam : Bool) : Bool :=
  !firstTime || qualifiedByExam

theorem qualification_violation_iff (first qualified : Bool) :
    qualificationMet first qualified = false ↔ first = true ∧ qualified = false := by
  simp [qualificationMet]

theorem collective_iff (f : Facts) :
    collective.active f = true ↔ f.complexCircumstances = true ∨ f.majorViolation = true := by
  simp [Rule.active, collective]

theorem review_iff (f : Facts) :
    review.active f = true ↔
      f.majorPublicInterest = true ∨
      ((f.directMajorPartyInterest = true ∨ f.directMajorThirdPartyInterest = true) ∧
        f.hearingCompleted = true) ∨
      (f.difficultAndComplexCase = true ∧ f.multipleLegalRelations = true) ∨
      f.otherLawOrRegulation = true := by
  simp [Rule.active, review, or_assoc]

/-- 精确刻画只改变听证事实就会新增审核义务的全部情形。 -/
theorem hearing_changes_review_iff (f : Facts) :
    (review.active { f with hearingCompleted := false } = false ∧
     review.active { f with hearingCompleted := true } = true) ↔
    (f.directMajorPartyInterest = true ∨ f.directMajorThirdPartyInterest = true) ∧
    f.majorPublicInterest = false ∧
    (f.difficultAndComplexCase = false ∨ f.multipleLegalRelations = false) ∧
    f.otherLawOrRegulation = false := by
  simp [Rule.active, review]
  grind

theorem procedures_iff (f : Facts) (c : Bool) (s : ReviewStatus) :
    proceduresMet f c s = true ↔
      (collective.active f = true → c = true) ∧ (review.active f = true → s = .passed) := by
  simp [proceduresMet]
  grind

/-- 任一事由成立，即使已集体讨论决定，也须事前审核通过。 -/
theorem review_required (f : Facts) (h : review.active f = true) (c : Bool) :
    proceduresMet f c .unreviewed = false ∧ proceduresMet f c .failed = false ∧
    (proceduresMet f c .passed = true ↔ (collective.active f = true → c = true)) := by
  simp [proceduresMet, h]
  grind

theorem collective_required (f : Facts) (h : collective.active f = true) (s : ReviewStatus) :
    proceduresMet f false s = false := by
  simp [proceduresMet, h]

/-- 固定仅直接关系第三人重大权益，保留任意集体讨论事由与审核状态。 -/
theorem third_party_hearing_boundary (complex major : Bool) (s : ReviewStatus) :
    let f : Facts := ⟨complex, major, false, false, true, false, false, false, false⟩
    review.active f = false ∧ proceduresMet f true s = true ∧
    review.active { f with hearingCompleted := true } = true ∧
    (proceduresMet { f with hearingCompleted := true } true s = true ↔ s = .passed) := by
  cases s <;> decide +revert

end CnLaw.Semantics.AdministrativePenaltyReview
