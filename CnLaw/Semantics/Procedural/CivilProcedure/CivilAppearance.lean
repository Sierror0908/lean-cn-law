import CnLaw.Kernel.Basic

namespace CnLaw.Semantics.CivilAppearance

/- 境内普通民事一审，受理后同一被告，答辩期届满时或以后核对已知记录。
   民诉法（2023 年修正）第 130 条、民诉法解释（2022 年修正）第 223 条。
   以答辩期间首日为偏移 0，末日及提交日均已依法核定。 -/

/-- 仅程序活动归入 neither。布尔值记录法院是否认定该实体行为为应诉答辩。 -/
inductive Response where
  | neither
  | defence (recognized : Bool)
  | statement (recognized : Bool)
  deriving DecidableEq, Repr

def Response.counts : Response → Bool
  | .neither => false
  | .defence b | .statement b => b

structure Record where
  lastDay : Nat
  firstObjection : Option Nat
  response : Response
  counterclaim : Bool
  wrongLevel : Bool
  exclusiveViolation : Bool
  wrongVenue : Bool
  deriving Repr

inductive Result where
  | review
  | lateNeedsAssessment
  | mandatoryBar
  | noDeeming
  | deemed (curesVenue : Bool)
  deriving DecidableEq, Repr

/-- 只判断异议审查和第 130 条第二款的效果，不裁断异议是否成立。 -/
def assess (r : Record) : Result :=
  match r.firstObjection with
  | some d => if d ≤ r.lastDay then .review else .lateNeedsAssessment
  | none =>
    if r.wrongLevel || r.exclusiveViolation then .mandatoryBar
    else if r.response.counts || r.counterclaim then .deemed r.wrongVenue
    else .noDeeming

theorem review_iff (r : Record) :
    assess r = .review ↔ ∃ d, r.firstObjection = some d ∧ d ≤ r.lastDay := by
  unfold assess
  cases r.firstObjection <;> simp <;> split <;> simp_all
  split <;> simp

theorem late_iff (r : Record) :
    assess r = .lateNeedsAssessment ↔ ∃ d, r.firstObjection = some d ∧ r.lastDay < d := by
  unfold assess
  cases r.firstObjection <;> simp <;> split <;> simp_all
  split <;> simp

/-- 在保留原异议的记录上追加或改变实体行为，不改变及时异议的审查义务。 -/
theorem review_preserved (r : Record) (h : assess r = .review)
    (answer : Response) (counter : Bool) :
    assess { r with response := answer, counterclaim := counter } = .review := by
  exact (review_iff _).mpr ((review_iff r).mp h)

theorem final_day_joint_defence (r : Record) (b : Bool) :
    assess { r with firstObjection := some r.lastDay, response := .defence b } = .review := by
  simp [assess]

theorem deemed_iff (r : Record) (cure : Bool) :
    assess r = .deemed cure ↔
      r.firstObjection = none ∧ r.wrongLevel = false ∧ r.exclusiveViolation = false ∧
      (r.response.counts = true ∨ r.counterclaim = true) ∧ r.wrongVenue = cure := by
  unfold assess
  grind

theorem mandatory_bar_iff (r : Record) :
    assess r = .mandatoryBar ↔ r.firstObjection = none ∧
      (r.wrongLevel = true ∨ r.exclusiveViolation = true) := by
  unfold assess
  grind

theorem no_deeming_iff (r : Record) :
    assess r = .noDeeming ↔ r.firstObjection = none ∧
      r.wrongLevel = false ∧ r.exclusiveViolation = false ∧
      r.response.counts = false ∧ r.counterclaim = false := by
  unfold assess
  grind

theorem counterclaim_cures_venue (r : Record) (hl : r.wrongLevel = false)
    (he : r.exclusiveViolation = false) (hv : r.wrongVenue = true) :
    assess { r with firstObjection := none, counterclaim := true } = .deemed true := by
  simp [assess, hl, he, hv]

theorem statement_without_counterclaim (r : Record) (hl : r.wrongLevel = false)
    (he : r.exclusiveViolation = false) (b : Bool) :
    assess { r with firstObjection := none, counterclaim := false, response := .statement b } =
      if b then .deemed r.wrongVenue else .noDeeming := by
  simp [assess, Response.counts, hl, he]

/-- 任意长度的答辩期都有一对仅改变异议、反诉的见证。 -/
theorem paired_boundary (last : Nat) :
    let r : Record := ⟨last, some last, .defence false, false, false, false, true⟩
    assess r = .review ∧
    assess { r with firstObjection := none, counterclaim := true } = .deemed true ∧
    assess { r with firstObjection := some (last + 1) } = .lateNeedsAssessment := by
  simp [assess]

end CnLaw.Semantics.CivilAppearance
