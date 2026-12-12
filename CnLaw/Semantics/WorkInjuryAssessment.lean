import CnLaw.Generated.WorkInjuryRegulationArticles26To28

/-!
《工伤保险条例》（国务院令第586号修订）第26、28条。
每个入口只检查本条申请条件。输入为截至申请时独立核实的期间，
未核实或时间倒置填 none。结果 none 待核，some false 表示不满足本条门槛。
-/

namespace CnLaw.Semantics.WorkInjuryAssessment

open CnLaw.Generated.WorkInjuryRegulationArticles26To28

theorem provisions_pinned :
    sec_26.articleNo = 26 ∧ sec_28.articleNo = 28 ∧
    sec_26.status = .inForce ∧ sec_28.status = .inForce := by decide

/-- 第26条。核验是否可以向省、自治区、直辖市劳动能力鉴定委员会申请再次鉴定。
省级结论为最终结论，不符合设区的市级结论这一前提。 -/
def reassess (originalApplicant cityConclusion dissatisfied : Option Bool)
    (daysSinceReceipt : Option Nat) : Option Bool :=
  match originalApplicant, cityConclusion, dissatisfied, daysSinceReceipt with
  | some a, some c, some d, some days => some (a && c && d && decide (days ≤ 15))
  | _, _, _, _ => none

inductive ReviewApplicant where
  | injuredWorker | closeRelative | employer | handlingAgency | other
  deriving DecidableEq

/-- 第28条。以申请人认为伤残情况发生变化为条件，无需预先认定伤残等级已改变。
期间按结论作出后已满的日历月计，满十二个月即满一年。 -/
def review (applicant : Option ReviewApplicant) (believesChanged : Option Bool)
    (monthsSinceDecision : Option Nat) : Option Bool :=
  match applicant, believesChanged, monthsSinceDecision with
  | some a, some b, some months => some (decide (a ≠ .other) && b && decide (12 ≤ months))
  | _, _, _ => none

theorem reassess_pending_iff (a c d : Option Bool) (days : Option Nat) :
    reassess a c d days = none ↔ a = none ∨ c = none ∨ d = none ∨ days = none := by
  cases a <;> cases c <;> cases d <;> cases days <;> simp [reassess]

theorem review_pending_iff (a : Option ReviewApplicant) (b : Option Bool) (months : Option Nat) :
    review a b months = none ↔ a = none ∨ b = none ∨ months = none := by
  cases a <;> cases b <;> cases months <;> simp [review]

theorem reassess_iff (a c d : Bool) (days : Nat) :
    reassess (some a) (some c) (some d) (some days) = some true ↔
      a = true ∧ c = true ∧ d = true ∧ days ≤ 15 := by
  simp [reassess, and_assoc]

theorem review_iff (a : ReviewApplicant) (b : Bool) (months : Nat) :
    review (some a) (some b) (some months) = some true ↔
      (a = .injuredWorker ∨ a = .closeRelative ∨ a = .employer ∨ a = .handlingAgency) ∧
      b = true ∧ 12 ≤ months := by
  cases a <;> simp [review]

theorem receipt_boundaries (a c d : Bool) (n : Nat) :
    reassess (some a) (some c) (some d) (some 0) = some (a && c && d) ∧
    reassess (some a) (some c) (some d) (some 15) = some (a && c && d) ∧
    reassess (some a) (some c) (some d) (some (16 + n)) = some false := by
  simp [reassess, show ¬ 16 + n ≤ 15 by omega]

theorem decision_boundaries (a : ReviewApplicant) (b : Bool) (n : Nat) :
    review (some a) (some b) (some 0) = some false ∧
    review (some a) (some b) (some 11) = some false ∧
    review (some a) (some b) (some (12 + n)) = some (decide (a ≠ .other) && b) := by
  simp [review]

/-- 收到已逾15日，不影响作出满一年后的复查申请。 -/
theorem expired_but_reviewable (days months : Nat) (hd : 15 < days) (hm : 12 ≤ months) :
    reassess (some true) (some true) (some true) (some days) = some false ∧
    review (some .injuredWorker) (some true) (some months) = some true := by
  simp [reassess, review, Nat.not_le.mpr hd, hm]

/-- 2025-01-01 同日作出并收到，分别在 2025-12-01、2026-02-01 申请。
另测迟延收到，两条申请路径可以同时开放。 -/
theorem acceptance_examples :
    reassess (some true) (some true) (some true) (some 334) = some false ∧
    review (some .injuredWorker) (some true) (some 11) = some false ∧
    reassess (some true) (some true) (some true) (some 396) = some false ∧
    review (some .injuredWorker) (some true) (some 13) = some true ∧
    reassess (some true) (some true) (some true) (some 15) = some true ∧
    review (some .injuredWorker) (some true) (some 12) = some true := by decide

end CnLaw.Semantics.WorkInjuryAssessment
