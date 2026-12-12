import Std

/-!
《中华人民共和国工会法》（2021 修正，2022-01-01 起施行）第十九条。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=94673

限基层工会主席、副主席、委员，任职日有正剩余固定期限。各量使用同一精确单位。
仅核算本条增量。法释〔2020〕17 号所附工会法解释第二条的期满起算另见法律映射。
-/

namespace CnLaw.Semantics.UnionContractExtension

abbrev Duration := { n : Nat // 0 < n }

/-- 专职使用实际任职期间，非专职使用任期。 -/
inductive Office where
  | fullTime (service : Duration)
  | nonFullTime (term : Duration)

/-- 两项事实都限于任职期间，须由外部核定。 -/
structure Exceptions where
  seriousFault : Bool
  reachedRetirementAge : Bool

def clearCase : Exceptions := ⟨false, false⟩

def total (remaining : Duration) (office : Office) (facts : Exceptions) : Nat :=
  if facts.seriousFault || facts.reachedRetirementAge then remaining.val
  else match office with
    | .fullTime service => remaining.val + service.val
    | .nonFullTime term => max remaining.val term.val

variable (r d : Duration) (office : Office) (facts : Exceptions)

theorem excluded (h : facts.seriousFault = true ∨ facts.reachedRetirementAge = true) :
    total r office facts = r.val := by
  rcases h with h | h <;> simp [total, h]

theorem fullTime_adds_service :
    total r (.fullTime d) clearCase = r.val + d.val := rfl

theorem nonFullTime_short (h : r.val < d.val) :
    total r (.nonFullTime d) clearCase = d.val :=
  Nat.max_eq_right (Nat.le_of_lt h)

theorem nonFullTime_equal_or_longer (h : d.val ≤ r.val) :
    total r (.nonFullTime d) clearCase = r.val :=
  Nat.max_eq_left h

theorem nonFullTime_extends_iff :
    r.val < total r (.nonFullTime d) facts ↔
      facts = clearCase ∧ r.val < d.val := by
  rcases facts with ⟨a, b⟩
  cases a <;> cases b <;> simp [total, clearCase] <;> omega

theorem fullTime_extends_iff :
    r.val < total r (.fullTime d) facts ↔ facts = clearCase := by
  rcases facts with ⟨a, b⟩
  cases a <;> cases b <;> simp [total, clearCase, d.property]

theorem never_shortens : r.val ≤ total r office facts := by
  unfold total
  split
  · exact Nat.le_refl _
  · cases office <;> simp <;> omega

/-- 仅在任职期间与任期相同、无例外时比较。差额恰为两段期限中较短的一段。 -/
theorem same_duration_gap :
    total r (.fullTime d) clearCase =
      total r (.nonFullTime d) clearCase + min r.val d.val := by
  simp [total, clearCase]
  omega

example :
    total ⟨12, by decide⟩ (.fullTime ⟨36, by decide⟩) clearCase = 48 ∧
    total ⟨12, by decide⟩ (.nonFullTime ⟨36, by decide⟩) clearCase = 36 := by
  decide

end CnLaw.Semantics.UnionContractExtension
