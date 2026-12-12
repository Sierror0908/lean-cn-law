import Init

/-!
普通民事诉讼的先予执行（单项金钱请求，单位为分）。
民事诉讼法（2023 年修正）第 109–111 条，民诉法解释（2022 年修正）第 169 条。
对应 CnLawNational.N.Procedural.S003 的规则，法源及适用边界见 docs/legal-mapping.md。
-/

namespace CnLaw.Semantics.CivilAdvanceExecution

inductive Stage where
  | beforeAcceptance | afterAcceptanceBeforeFinalJudgment | finalJudgmentIssued
  deriving DecidableEq

/-- 前五种对应第 109 条第一项。其他请求仍可因紧急需要进入第三项。 -/
inductive Claim where
  | elderSupport | maintenance | childSupport | survivorBenefits | medical | laborPay | other
  deriving DecidableEq

inductive Security where
  | notOrdered | orderedAndProvided | orderedButMissing
  deriving DecidableEq

structure Facts where
  stage : Stage
  applied : Bool
  claim : Claim
  emergencyRequiresAdvance : Bool
  rightsAndDutiesClear : Bool
  /-- 不先予执行将严重影响申请人的生活或者生产经营。 -/
  seriousImpact : Bool
  respondentCapable : Bool
  security : Security
  requestedFen : Nat
  urgentFen : Nat

def prerequisites (f : Facts) : Bool :=
  f.applied && f.stage == .afterAcceptanceBeforeFinalJudgment &&
  (f.claim != .other || f.emergencyRequiresAdvance) &&
  f.rightsAndDutiesClear && f.seriousImpact && f.respondentCapable

theorem prerequisites_iff (f : Facts) :
    prerequisites f = true ↔
      f.applied = true ∧ f.stage = .afterAcceptanceBeforeFinalJudgment ∧
      (f.claim ≠ .other ∨ f.emergencyRequiresAdvance = true) ∧
      f.rightsAndDutiesClear = true ∧ f.seriousImpact = true ∧ f.respondentCapable = true := by
  simp [prerequisites, and_assoc]

inductive Result where
  | unavailable
  | rejectForSecurity
  | discretionary (ceilingFen : Nat)
  deriving DecidableEq, Repr

/-- 缺保驳回只针对已有申请。其他不满足条件的情形只说明不可给付。 -/
def assess (f : Facts) : Result :=
  if f.applied && f.security == .orderedButMissing then .rejectForSecurity
  else if prerequisites f && 0 < min f.requestedFen f.urgentFen then
    .discretionary (min f.requestedFen f.urgentFen)
  else .unavailable

/-- 检查拟裁定的正金额，不自动按上限作出裁定。 -/
def permits (f : Facts) (amount : Nat) : Bool :=
  match assess f with
  | .discretionary cap => decide (0 < amount ∧ amount ≤ cap)
  | _ => false

theorem reject_iff (f : Facts) :
    assess f = .rejectForSecurity ↔ f.applied = true ∧ f.security = .orderedButMissing := by
  simp only [assess, Bool.and_eq_true, beq_iff_eq]
  split
  · simp_all
  · rename_i h
    rw [iff_false_intro h]
    split <;> simp

theorem unavailable_iff (f : Facts) :
    assess f = .unavailable ↔
      ¬ (f.applied = true ∧ f.security = .orderedButMissing) ∧
      (prerequisites f = false ∨ f.requestedFen = 0 ∨ f.urgentFen = 0) := by
  simp only [assess, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split
  · simp_all
  · rename_i h
    simp only [h, not_false_eq_true, true_and]
    cases hp : prerequisites f <;> simp <;> split <;> simp_all <;> omega

theorem ceiling_iff (f : Facts) (cap : Nat) :
    assess f = .discretionary cap ↔
      prerequisites f = true ∧ f.security ≠ .orderedButMissing ∧
      0 < f.requestedFen ∧ 0 < f.urgentFen ∧ cap = min f.requestedFen f.urgentFen := by
  by_cases h : prerequisites f = true
  · have ha : f.applied = true := by
      exact ((prerequisites_iff f).mp h).1
    simp [assess, ha, h, eq_comm (a := cap), Nat.lt_min]
    split
    · simp_all
    · rename_i hs
      simp only [hs, not_false_eq_true, true_and]
      split <;> grind
  · simp [assess, h]
    split <;> simp

theorem permits_iff (f : Facts) (a : Nat) :
    permits f a = true ↔
      prerequisites f = true ∧ f.security ≠ .orderedButMissing ∧
      0 < a ∧ a ≤ f.requestedFen ∧ a ≤ f.urgentFen := by
  have aux : permits f a = true ↔
      ∃ c, assess f = .discretionary c ∧ 0 < a ∧ a ≤ c := by
    cases h : assess f <;> simp [permits, h]
  rw [aux]
  simp only [ceiling_iff]
  constructor
  · rintro ⟨c, ⟨hp, hs, _, _, rfl⟩, ha, hc⟩
    exact ⟨hp, hs, ha, by omega⟩
  · rintro ⟨hp, hs, ha, hr, hu⟩
    exact ⟨min f.requestedFen f.urgentFen, ⟨hp, hs, by omega, by omega, rfl⟩, ha, by omega⟩

theorem ceiling_is_greatest (f : Facts) (cap : Nat) (h : assess f = .discretionary cap) :
    permits f cap = true ∧ ∀ a, permits f a = true → a ≤ cap := by
  obtain ⟨hp, hs, hr, hu, rfl⟩ := (ceiling_iff f cap).mp h
  constructor
  · exact (permits_iff _ _).mpr ⟨hp, hs, by omega⟩
  · intro a ha
    obtain ⟨_, _, _, har, hau⟩ := (permits_iff _ _).mp ha
    omega

theorem no_capacity (f : Facts) (h : f.respondentCapable = false) (a : Nat) :
    permits f a = false := by
  simp [← Bool.not_eq_true, permits_iff, prerequisites, h]

theorem other_requires_emergency (f : Facts) (hc : f.claim = .other)
    (a : Nat) (ha : permits f a = true) : f.emergencyRequiresAdvance = true := by
  have hp := ((permits_iff f a).mp ha).1
  simp [prerequisites, hc] at hp
  exact hp.1.1.1.2

/-- 记录同一当事人对同一已作出裁定的复议状态，输入为符合程序要求的复议申请。
仅刻画提出复议的效果，其他影响执行的事由及复议审查结果另论。 -/
structure Order where
  amountFen : Nat
  reviewUsed : Bool
  executing : Bool

def requestReview (o : Order) : Option Order :=
  if o.reviewUsed then none else some { o with reviewUsed := true }

theorem review_none_iff (o : Order) :
    requestReview o = none ↔ o.reviewUsed = true := by simp [requestReview]

theorem review_once_no_stay (o : Order) (h : o.reviewUsed = false) :
    ∃ next, requestReview o = some next ∧ requestReview next = none ∧
      next.executing = o.executing ∧ next.amountFen = o.amountFen := by
  simp [requestReview, h]

def medical : Facts :=
  ⟨.afterAcceptanceBeforeFinalJudgment, true, .medical, false, true, true, true,
    .notOrdered, 8000000, 3000000⟩

theorem medical_boundary :
    assess medical = .discretionary 3000000 ∧ permits medical 3000001 = false ∧
    assess { medical with respondentCapable := false } = .unavailable ∧
    assess { medical with security := .orderedButMissing } = .rejectForSecurity ∧
    assess { medical with requestedFen := 2000000, security := .orderedAndProvided } =
      .discretionary 2000000 := by decide

def demoOutput : IO Unit := do
  IO.println s!"民事先予执行（分）医疗费请求8000000、急需3000000：{repr (assess medical)}"
  IO.println s!"被申请人无履行能力：{repr (assess { medical with respondentCapable := false })}"

end CnLaw.Semantics.CivilAdvanceExecution
