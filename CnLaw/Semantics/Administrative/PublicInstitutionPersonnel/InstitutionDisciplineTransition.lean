import Init

/-!
《事业单位工作人员处分规定》（人社部发〔2023〕58号）第2、42、45条。
https://zsgx.mohrss.gov.cn/zsgx/htmlDocument/2024-01-10/detail_49961.html
仅选择任免机关、事业单位处分事业单位工作人员的实体依据。以发布施行日
（2023年11月6日）为界，行为时间和结案状态由案卷确定。
-/

namespace CnLaw.Semantics.InstitutionDisciplineTransition

inductive Staff where
  | managerial
  | other
  deriving DecidableEq

/-- 施行前已结案的案件，区分是否需要复核或申诉。 -/
inductive Remedy where
  | review
  | appeal
  | neither
  deriving DecidableEq

/-- 已核实的评价。仅新旧均认定违规违纪违法时才比较新规相对旧规的处理。 -/
inductive Assessment where
  | notViolationAtTime (violationNow : Bool)
  | noLongerViolation
  | bothViolation (newVsOld : Ordering)
  deriving DecidableEq

/-- 后两种构造均限施行前发生的行为。 -/
inductive CaseHistory where
  | onOrAfterPublication
  | closedBefore (request : Remedy)
  | pendingAtPublication (facts : Assessment)
  deriving DecidableEq

inductive Basis where
  | publicEmployeeLawChaptersTwoThree
  | thenApplicable
  | atConduct
  | provisions2023
  | noReviewOrAppeal
  deriving DecidableEq

/-- 第2条第2款仅在此分流实体问题。第42条已结案分支保留“当时”的表述。 -/
def basis : Staff → CaseHistory → Basis
  | .managerial, _ => .publicEmployeeLawChaptersTwoThree
  | .other, .onOrAfterPublication => .provisions2023
  | .other, .closedBefore .neither => .noReviewOrAppeal
  | .other, .closedBefore _ => .thenApplicable
  | .other, .pendingAtPublication .noLongerViolation => .provisions2023
  | .other, .pendingAtPublication (.bothViolation .lt) => .provisions2023
  | .other, .pendingAtPublication _ => .atConduct

theorem managerial_route_iff (s : Staff) (h : CaseHistory) :
    basis s h = .publicEmployeeLawChaptersTwoThree ↔ s = .managerial := by
  cases s
  · simp [basis]
  · cases h with
    | onOrAfterPublication => decide
    | closedBefore r => cases r <;> decide
    | pendingAtPublication f =>
      cases f with
      | notViolationAtTime b => cases b <;> decide
      | noLongerViolation => decide
      | bothViolation c => cases c <;> decide

theorem publication_inclusive (s : Staff) :
    basis s .onOrAfterPublication = .provisions2023 ↔ s = .other := by
  cases s <;> decide

theorem closed_then_iff (r : Remedy) :
    basis .other (.closedBefore r) = .thenApplicable ↔ r = .review ∨ r = .appeal := by
  cases r <;> decide

theorem closed_no_request_iff (r : Remedy) :
    basis .other (.closedBefore r) = .noReviewOrAppeal ↔ r = .neither := by
  cases r <;> decide

theorem pending_new_iff (f : Assessment) :
    basis .other (.pendingAtPublication f) = .provisions2023 ↔
      f = .noLongerViolation ∨ f = .bothViolation .lt := by
  cases f with
  | notViolationAtTime b => cases b <;> decide
  | noLongerViolation => decide
  | bothViolation c => cases c <;> decide

theorem pending_old_iff (f : Assessment) :
    basis .other (.pendingAtPublication f) = .atConduct ↔
      (∃ b, f = .notViolationAtTime b) ∨ f = .bothViolation .eq ∨ f = .bothViolation .gt := by
  cases f with
  | notViolationAtTime b => exact ⟨fun _ => .inl ⟨b, rfl⟩, fun _ => rfl⟩
  | noLongerViolation => simp [basis]
  | bothViolation c => cases c <;> simp [basis]

/-- 假设旧规记过、新规警告且已核实处理较轻。 -/
theorem lighter_pending_vs_closed_review :
    basis .other (.pendingAtPublication (.bothViolation .lt)) = .provisions2023 ∧
    basis .other (.closedBefore .review) = .thenApplicable := by decide

end CnLaw.Semantics.InstitutionDisciplineTransition
