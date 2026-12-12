import Init

/-!
# 工伤认定决定期限

沿用 corpus/work_injury_regulation_article_17.md 的《工伤保险条例》版本
（国务院令第586号修订，2011-01-01施行）。该节录未含第二十条，以下据
https://xzfg.moj.gov.cn/mobile/law/detail?LawID=610 核对。

第二十条　社会保险行政部门应当自受理工伤认定申请之日起60日内作出工伤认定的决定，并书面通知申请工伤认定的职工或者其近亲属和该职工所在单位。

社会保险行政部门对受理的事实清楚、权利义务明确的工伤认定申请，应当在15日内作出工伤认定的决定。

作出工伤认定决定需要以司法机关或者有关行政主管部门的结论为依据的，在司法机关或者有关行政主管部门尚未作出结论期间，作出工伤认定决定的时限中止。

仅核验作出决定的用时。受理、两项明确性判断和中止期间由外部核实。
不计算申请期限、日历起讫、节假日顺延或书面通知。
-/

namespace CnLaw.Semantics.WorkInjuryDecisionPeriod

/-- 受理至核验日（仍未决定）或实际决定日的经过日数，尚未扣除中止。 -/
inductive Endpoint where
  | pending (days : Nat)
  | decided (days : Nat)

def Endpoint.elapsed : Endpoint → Nat
  | .pending n | .decided n => n

/-- 仅计必须作为依据且尚未作出的结论所涉等待日数。
    已结束和仍在持续的期间均截至核验端点，重叠日由输入方去重。 -/
inductive Suspension where
  | absent
  | judicial (days : Nat)
  | administrative (days : Nat)
  | both (unionDays : Nat)

def Suspension.days : Suspension → Nat
  | .absent => 0
  | .judicial n | .administrative n | .both n => n

def limitDays (factsClear rightsAndDutiesClear : Bool) : Nat :=
  if factsClear && rightsAndDutiesClear then 15 else 60

/-- 返回是否超期。任一关键事实未知，或中止日数超过经过日数，均待核。 -/
def overdue (factsClear rightsAndDutiesClear : Option Bool)
    (endpoint : Option Endpoint) (suspension : Option Suspension) : Option Bool := do
  let facts ← factsClear
  let rights ← rightsAndDutiesClear
  let e ← endpoint
  let s ← suspension
  guard (s.days ≤ e.elapsed)
  return decide (limitDays facts rights < e.elapsed - s.days)

theorem limit_cases (f r : Bool) :
    (limitDays f r = 15 ↔ f = true ∧ r = true) ∧
    (limitDays f r = 60 ↔ f = false ∨ r = false) := by
  cases f <;> cases r <;> decide

theorem pending_review_iff (f r : Option Bool) (e : Option Endpoint)
    (s : Option Suspension) :
    overdue f r e s = none ↔
      f = none ∨ r = none ∨ e = none ∨ s = none ∨
      ∃ ep sp, e = some ep ∧ s = some sp ∧ ep.elapsed < sp.days := by
  cases f <;> cases r <;> cases e <;> cases s <;> simp [overdue, guard]

/-- 在有效输入上，扣除中止期间等价于将期限后移同样天数。 -/
theorem overdue_eq (f r : Bool) (e : Endpoint) (s : Suspension)
    (h : s.days ≤ e.elapsed) :
    overdue (some f) (some r) (some e) (some s) =
      some (decide (limitDays f r + s.days < e.elapsed)) := by
  simp [overdue, guard, h, Nat.lt_sub_iff_add_lt]

theorem last_day (f r : Bool) (e : Endpoint) (s : Suspension)
    (h : e.elapsed = limitDays f r + s.days) :
    overdue (some f) (some r) (some e) (some s) = some false := by
  rw [overdue_eq f r e s (by omega), h]
  simp

theorem next_day (f r : Bool) (e : Endpoint) (s : Suspension)
    (h : e.elapsed = limitDays f r + s.days + 1) :
    overdue (some f) (some r) (some e) (some s) = some true := by
  rw [overdue_eq f r e s (by omega), h]
  simp

theorem fully_suspended (f r : Bool) (e : Endpoint) (s : Suspension)
    (h : e.elapsed = s.days) :
    overdue (some f) (some r) (some e) (some s) = some false := by
  rw [overdue_eq f r e s (by omega)]
  simp [h]

theorem day_sixteen (f r : Bool) :
    overdue (some f) (some r) (some (.pending 16)) (some .absent) =
      some (f && r) := by
  cases f <;> cases r <;> rfl

example :
    overdue (some true) (some true) (some (.pending 16)) (some (.judicial 1)) = some false ∧
    overdue (some false) (some true) (some (.decided 62)) (some (.administrative 1)) =
      some true ∧
    overdue (some false) (some true) (some (.decided 62)) (some (.both 2)) = some false ∧
    overdue (some true) (some true) (some (.pending 1)) (some (.judicial 2)) = none := by
  decide

end CnLaw.Semantics.WorkInjuryDecisionPeriod
