import CnLaw.Semantics.Social.LaborContract.LaborContract

/-! 法释〔2025〕12号第十一条、第二十一条。仅处理实际期满后继续工作的场景。
原文见 corpus/labor_dispute_interp2.md。按请求逐项查询，不推定自动续订。 -/

namespace CnLaw.Semantics.LaborExpiryClaims

/-- 有效日历日期 YYYYMMDD 表示规范快照。个案适用、实际期满（已核对第八条
等续延事由）和期满后继续工作分别核实。 -/
structure Context where
  day : Nat
  applies : Bool
  expired : Bool
  continued : Bool

/-- 每个构造子表示劳动者实际提出的特定请求及其专属事实。
第一款用同一起点、同一精度的整数时长，分别量到未异议期间终点和一个月届满点。
第二款接收另行核定的资格，可来自第十四条现行入口，不在此累计订约次数。 -/
inductive Claim where
  | renewOnOriginalTerms (unopposed monthSpan : Nat)
  | openEndedOnOriginalTerms (eligible : Bool)
  | consequencesOfTermination (byEmployer : Bool)
  | otherOrAbsent
  deriving Repr

private def inScope (c : Context) : Bool :=
  LaborContract.article14CurrentCandidate.basis.activeOn c.day &&
    c.applies && c.expired && c.continued

/-- 缺少所需事实时传入 none。返回 none 表示本入口无法评价，
some false 仅指相应款支持要件未齐，不推导驳回。 -/
def supports (c : Context) (request : Option Claim) : Option Bool := do
  if !inScope c then none
  else
    match ← request with
    | .renewOnOriginalTerms elapsed span =>
      if span = 0 then none else some (decide (span < elapsed))
    | .openEndedOnOriginalTerms eligible => some eligible
    | .consequencesOfTermination byEmployer => some byEmployer
    | .otherOrAbsent => none

private theorem scope_iff (c : Context) :
    inScope c = true ↔ 20250901 ≤ c.day ∧ c.applies ∧ c.expired ∧ c.continued := by
  simp [inScope, LaborContract.article14CurrentCandidate,
    Interpretation.AuthorityBasis.activeOn, and_assoc]

theorem outside_scope (c : Context) (r : Option Claim)
    (h : c.day < 20250901 ∨ c.applies = false ∨ c.expired = false ∨ c.continued = false) :
    supports c r = none := by
  have off : inScope c ≠ true := by
    intro on
    obtain ⟨hd, ha, hx, hc⟩ := (scope_iff c).mp on
    simp [Nat.not_lt.mpr hd, ha, hx, hc] at h
  simp [supports, off]

theorem unresolved (c : Context) (elapsed : Nat) :
    supports c none = none ∧ supports c (some .otherOrAbsent) = none ∧
    supports c (some (.renewOnOriginalTerms elapsed 0)) = none := by
  cases h : inScope c <;> simp [supports, h]

theorem renewal_iff (c : Context) (elapsed span : Nat) :
    supports c (some (.renewOnOriginalTerms elapsed span)) = some true ↔
      20250901 ≤ c.day ∧ c.applies ∧ c.expired ∧ c.continued ∧
      0 < span ∧ span < elapsed := by
  simp [supports, scope_iff, and_assoc, Nat.pos_iff_ne_zero]

theorem one_month_boundary (c : Context) (span extra : Nat)
    (h : 20250901 ≤ c.day ∧ c.applies ∧ c.expired ∧ c.continued)
    (hs : 0 < span) (he : 0 < extra) :
    supports c (some (.renewOnOriginalTerms span span)) = some false ∧
    supports c (some (.renewOnOriginalTerms (span + extra) span)) = some true := by
  simp [supports, (scope_iff c).mpr h, Nat.ne_of_gt hs, he]

theorem open_ended_result (c : Context) (eligible : Bool)
    (h : 20250901 ≤ c.day ∧ c.applies ∧ c.expired ∧ c.continued) :
    supports c (some (.openEndedOnOriginalTerms eligible)) = some eligible := by
  simp [supports, (scope_iff c).mpr h]

/-- 第十四条第二款第三项路径：同日复用现行入口，待查资格不能变成否定结论。 -/
theorem article14_handoff (c : Context) (facts : Option LaborContract.CurrentRenewalCase)
    (h : 20250901 ≤ c.day ∧ c.applies ∧ c.expired ∧ c.continued) :
    supports c ((LaborContract.mustSignOpenEndedAt c.day facts).map
      Claim.openEndedOnOriginalTerms) = LaborContract.mustSignOpenEndedAt c.day facts := by
  cases LaborContract.mustSignOpenEndedAt c.day facts with
  | none => exact (unresolved c 0).1
  | some eligible => exact open_ended_result c eligible h

theorem termination_result (c : Context) (byEmployer : Bool)
    (h : 20250901 ≤ c.day ∧ c.applies ∧ c.expired ∧ c.continued) :
    supports c (some (.consequencesOfTermination byEmployer)) = some byEmployer := by
  simp [supports, (scope_iff c).mpr h]

end CnLaw.Semantics.LaborExpiryClaims
