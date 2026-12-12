import Init

/-!
《中华人民共和国民事诉讼法》（2023 年修正）第 62、63 条，
《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》（2022 年修正）第 89 条。
https://enipc.court.gov.cn/zh-cn/news/view-6231.html
https://www.court.gov.cn/zixun/xiangqing/353651.html

One principal and one agent. Assume a duly filed written instrument and no
subsequent ratification. The summary-procedure oral route is outside this model.
The caller identifies the specific grants in force for the matter at issue.
-/
namespace CnLaw.Semantics.CivilLitigationAuthority

inductive Act where
  | acknowledgeClaim | abandonClaim | modifyClaim | settle | counterclaim | appeal
  deriving DecidableEq, Repr

/-- Only the six special powers are recorded. An empty list includes the case
of “全权代理” alone. Ordinary procedural powers are outside the projection. -/
abbrev Grants := List Act

/-- Test the special authorization requirement alone. -/
def authorized (grants : Grants) (act : Act) : Bool :=
  decide (act ∈ grants)

theorem blanket_denies_all (act : Act) : authorized [] act = false := by
  simp [authorized]

/-- Characterize every newly available power, including overlapping grants. -/
theorem newly_authorized_iff (old extra : Grants) (act : Act) :
    (authorized old act = false ∧ authorized (extra ++ old) act = true) ↔
      act ∈ extra ∧ act ∉ old := by
  simp [authorized]
  grind

theorem grant_one (old : Grants) (added queried : Act) :
    authorized (added :: old) queried =
      if queried = added then true else authorized old queried := by
  by_cases h : queried = added <;> simp [authorized, h]

theorem other_unchanged (old : Grants) {added queried : Act} (h : queried ≠ added) :
    authorized (added :: old) queried = authorized old queried := by
  rw [grant_one, ite_eq_right h]

theorem settlement_only (act : Act) :
    authorized [.settle] act = true ↔ act = .settle := by
  simp [authorized]

theorem settlement_and_counterclaim (act : Act) :
    authorized [.counterclaim, .settle] act = true ↔ act = .counterclaim ∨ act = .settle := by
  simp [authorized]

example : authorized [.settle] .settle = true ∧
    authorized [.settle] .counterclaim = false ∧
    authorized [.counterclaim, .settle] .counterclaim = true ∧
    authorized [.counterclaim, .settle] .appeal = false := by decide

/-- Article 63 covers changes beyond the six powers, so the event is supplied
independently of any difference between two lists. -/
inductive Event where
  | unchanged | varied | terminated
  deriving DecidableEq, Repr

inductive Duty where
  | partyWritesToCourt | courtNotifiesOpponent
  deriving DecidableEq, Repr

/-- Record outstanding steps only. No inference about the effective date of
a variation or termination follows from either notification. -/
def outstanding (event : Event) (writtenToCourt opponentNotifiedByCourt : Bool) : List Duty :=
  match event with
  | .unchanged => []
  | .varied | .terminated =>
    (if writtenToCourt then [] else [Duty.partyWritesToCourt]) ++
    (if opponentNotifiedByCourt then [] else [Duty.courtNotifiesOpponent])

theorem party_duty_iff (e : Event) (w n : Bool) :
    Duty.partyWritesToCourt ∈ outstanding e w n ↔
      (e = .varied ∨ e = .terminated) ∧ w = false := by
  cases e <;> cases w <;> cases n <;> decide

theorem court_duty_iff (e : Event) (w n : Bool) :
    Duty.courtNotifiesOpponent ∈ outstanding e w n ↔
      (e = .varied ∨ e = .terminated) ∧ n = false := by
  cases e <;> cases w <;> cases n <;> decide

theorem complete_iff (e : Event) (w n : Bool) :
    outstanding e w n = [] ↔ e = .unchanged ∨ (w = true ∧ n = true) := by
  cases e <;> cases w <;> cases n <;> decide

end CnLaw.Semantics.CivilLitigationAuthority
