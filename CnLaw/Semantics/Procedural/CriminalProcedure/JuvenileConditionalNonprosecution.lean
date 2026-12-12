import Std

/-!
《刑事诉讼法》（2018 年修正）第 282–284 条，结合《人民检察院刑事诉讼规则》
第 469–480 条。法源和输入约定见 docs/legal-mapping.md。只核验双方意见一致的案件。
-/
namespace CnLaw.Semantics.JuvenileConditionalNonprosecution

/-- 可能判处的合法刑罚。较轻刑种不折算为有期徒刑月数。 -/
inductive Forecast where
  | lighter
  | fixed (months : Nat)
  | heavier

def withinCeiling : Forecast → Bool
  | .lighter => true
  | .fixed m => decide (6 ≤ m ∧ m ≤ 12)
  | .heavier => false

/-- 针对拟处理方式的共同意见，撤回限于作出起诉决定前。 -/
inductive Position where
  | noObjection
  | conditionsOnly
  | withdrawn
  | objection
  | innocenceEstablished
  deriving DecidableEq

structure CaseFacts where
  juvenile : Bool
  chapter : Nat
  forecast : Forecast
  chargeable : Bool
  remorse : Bool
  policeHeard : Bool
  victimHeard : Bool
  /-- 其余听取意见及全部笔录附卷手续完成。 -/
  hearingComplete : Bool

def eligible (c : CaseFacts) : Bool :=
  c.juvenile && decide (4 ≤ c.chapter ∧ c.chapter ≤ 6) &&
    withinCeiling c.forecast && c.chargeable && c.remorse

inductive Entry where
  | outside
  | awaitHearing
  | mayDecide
  | mustProsecute
  | mustDecline
  deriving DecidableEq

/-- 先核初审事实，再处理拟决定阶段的无罪辩解和仍然有效的异议。 -/
def entry (c : CaseFacts) (p : Position) : Entry :=
  if !eligible c then .outside
  else if p = .innocenceEstablished then .mustDecline
  else if p = .objection then .mustProsecute
  else if c.policeHeard && c.victimHeard && c.hearingComplete then .mayDecide
  else .awaitHearing

theorem fixed_iff (m : Nat) :
    withinCeiling (.fixed m) = true ↔ 6 ≤ m ∧ m ≤ 12 := by simp [withinCeiling]

theorem permission_iff (c : CaseFacts) (p : Position) :
    entry c p = .mayDecide ↔
      c.juvenile ∧ (4 ≤ c.chapter ∧ c.chapter ≤ 6) ∧ withinCeiling c.forecast ∧
      c.chargeable ∧ c.remorse ∧ c.policeHeard ∧ c.victimHeard ∧ c.hearingComplete ∧
      p ≠ .innocenceEstablished ∧ p ≠ .objection := by
  simp [entry, eligible]
  <;> grind

theorem objection_iff (c : CaseFacts) (p : Position) :
    entry c p = .mustProsecute ↔ eligible c ∧ p = .objection := by
  cases p <;> cases h : eligible c <;> simp [entry, h] <;> split <;> decide

theorem innocence (c : CaseFacts) (h : eligible c) :
    entry c .innocenceEstablished = .mustDecline := by simp [entry, h]

theorem outside_iff (c : CaseFacts) (p : Position) :
    entry c p = .outside ↔ eligible c = false := by
  unfold entry
  grind

theorem pending_iff (c : CaseFacts) (p : Position) :
    entry c p = .awaitHearing ↔ eligible c ∧ p ≠ .innocenceEstablished ∧ p ≠ .objection ∧
      (c.policeHeard = false ∨ c.victimHeard = false ∨ c.hearingComplete = false) := by
  simp [entry] <;> grind

/-- 分别评价治安和监督管理违规。“多次”由办案事实认定，不设次数阈值。 -/
inductive Breach where
  | publicOrder
  | supervision

inductive Event where
  | newCrime
  | discovery (beforeDecision needsProsecution : Bool)
  | violation (kind : Breach) (seriousConsequences repeated : Bool)

def ground : Event → Bool
  | .newCrime => true
  | .discovery prior needed => prior && needed
  | .violation _ harm repeated => harm || repeated

/-- 决定日开始的第一个月编号为 0。前罪记发现时间，新罪记实施时间。 -/
structure Record where
  month : Nat
  event : Event

def triggered (term elapsed : Nat) (rs : List Record) : Bool :=
  rs.any fun r => decide (r.month < term ∧ r.month ≤ elapsed) && ground r.event

inductive Outcome where
  | invalidTerm
  | observing
  | revokeAndProsecute
  | mustDecline
  deriving DecidableEq

/-- 已实际作出附条件不起诉决定。elapsed 是已满月数，当月仅纳入已发生事实。 -/
def outcome (term elapsed : Nat) (rs : List Record) : Outcome :=
  if 6 ≤ term ∧ term ≤ 12 then
    if triggered term elapsed rs then .revokeAndProsecute
    else if term ≤ elapsed then .mustDecline else .observing
  else .invalidTerm

theorem invalid_iff (t e : Nat) (rs : List Record) :
    outcome t e rs = .invalidTerm ↔ t < 6 ∨ 12 < t := by
  unfold outcome
  grind

theorem revoke_iff (t e : Nat) (rs : List Record) :
    outcome t e rs = .revokeAndProsecute ↔
      (6 ≤ t ∧ t ≤ 12) ∧ ∃ r ∈ rs, r.month < t ∧ r.month ≤ e ∧ ground r.event := by
  by_cases h : triggered t e rs = true <;> simp [outcome, h] <;>
    simp [triggered, List.any_eq_true] at h <;> grind

theorem expiry_iff (t e : Nat) (rs : List Record) :
    outcome t e rs = .mustDecline ↔
      (6 ≤ t ∧ t ≤ 12) ∧ t ≤ e ∧ ∀ r ∈ rs, r.month < t → ground r.event = false := by
  by_cases h : triggered t e rs = true <;> simp [outcome, h] <;>
    simp [triggered, List.any_eq_true] at h <;> grind

theorem observing_iff (t e : Nat) (rs : List Record) :
    outcome t e rs = .observing ↔
      (6 ≤ t ∧ t ≤ 12) ∧ e < t ∧ ∀ r ∈ rs, r.month ≤ e → ground r.event = false := by
  by_cases h : triggered t e rs = true <;> simp [outcome, h] <;>
    simp [triggered, List.any_eq_true] at h <;> grind

theorem discovery_iff (prior needed : Bool) :
    ground (.discovery prior needed) = true ↔ prior ∧ needed := by simp [ground]

theorem violation_iff (k : Breach) (harm repeated : Bool) :
    ground (.violation k harm repeated) = true ↔ harm ∨ repeated := by simp [ground]

theorem new_crime_now (t m : Nat) (rs : List Record) (ht : 6 ≤ t ∧ t ≤ 12)
    (hm : m < t) (h : ⟨m, .newCrime⟩ ∈ rs) :
    outcome t m rs = .revokeAndProsecute :=
  (revoke_iff t m rs).mpr ⟨ht, _, h, hm, Nat.le_refl m, rfl⟩

theorem single_minor (t m : Nat) (k : Breach) (ht : 6 ≤ t ∧ t ≤ 12) (hm : m < t) :
    outcome t t [⟨m, .violation k false false⟩] = .mustDecline ∧
    outcome t t [⟨m, .newCrime⟩] = .revokeAndProsecute := by
  simp [outcome, ht, triggered, ground, hm, Nat.le_of_lt hm]

example :
    entry ⟨true, 4, .fixed 12, true, true, true, true, true⟩ .noObjection = .mayDecide ∧
    outcome 6 6 [⟨2, .violation .supervision false false⟩] = .mustDecline ∧
    outcome 6 6 [⟨2, .newCrime⟩] = .revokeAndProsecute := by decide

end CnLaw.Semantics.JuvenileConditionalNonprosecution
