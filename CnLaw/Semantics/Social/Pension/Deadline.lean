import CnLaw.Generated.Social.SocialInsuranceAdministrationArticle18
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 《社会保险经办条例》（国务院令第 765 号，2023-12-01 施行）第十八条。
限已确认适用本条的基本养老金申领。只核验办结期限，不判断待遇资格或发放时间。 -/
namespace CnLaw.Semantics.PensionDeadline

theorem source_exists :
    (TextPosition.ofPath? Generated.corpusDigest?
      Generated.SocialInsuranceAdministrationArticle18.sec_18 [1]).isSome = true := by
  decide

/-- 收件是时间锚点。首日是否计入由适用口径核定。 -/
inductive Start where
  | includeReceipt
  | afterReceipt
  deriving Repr

/-- 同一纪元下的连续自然日序号。日历按时间顺序覆盖收件日至办结日前一日，
每个自然日一项，调休上班为 true。日历未经核定或任一天未知时整表填 none。 -/
structure Facts where
  received : Option Nat
  completed : Option Nat
  start : Option Start
  calendar : Option (List Bool)

/-- 办结日开始前已用的工作日数。 -/
def elapsed (s : Start) (days : List Bool) : Nat :=
  match s with
  | .includeReceipt => days.count true
  | .afterReceipt => days.tail.count true

inductive Result where
  | pending
  | timely
  | overdue
  deriving DecidableEq, Repr

def check (f : Facts) : Result :=
  match f.received, f.completed, f.start, f.calendar with
  | some r, some c, some s, some days =>
    if c = r + days.length then
      if elapsed s days < 20 then .timely else .overdue
    else .pending
  | _, _, _, _ => .pending

theorem pending_iff (f : Facts) :
    check f = .pending ↔
      f.received = none ∨ f.completed = none ∨ f.start = none ∨ f.calendar = none ∨
      ∃ r c days, f.received = some r ∧ f.completed = some c ∧
        f.calendar = some days ∧ c ≠ r + days.length := by
  rcases f with ⟨_ | r, _ | c, _ | s, _ | days⟩ <;> simp [check]
  split <;> simp_all

theorem reversed_pending (r c : Nat) (s : Start) (days : List Bool) (h : c < r) :
    check ⟨some r, some c, some s, some days⟩ = .pending := by
  simp [check, show c ≠ r + days.length by omega]

theorem same_day (r : Nat) (s : Start) :
    check ⟨some r, some r, some s, some []⟩ = .timely := by
  cases s <;> simp [check, elapsed]

theorem receipt_rule (day : Bool) (rest : List Bool) :
    elapsed .includeReceipt (day :: rest) =
      elapsed .afterReceipt (day :: rest) + (if day then 1 else 0) := by
  cases day <;> simp [elapsed]

theorem nonwork_ignored (before after : List Bool) :
    (before ++ false :: after).count true = (before ++ after).count true := by
  simp

theorem deadline_iff (r : Nat) (s : Start) (days : List Bool) :
    let f : Facts := ⟨some r, some (r + days.length), some s, some days⟩
    (check f = .timely ↔ elapsed s days < 20) ∧
    (check f = .overdue ↔ 20 ≤ elapsed s days) := by
  simp [check]

/-- 办结日若为工作日，其序号为此前已用工作日数加一。 -/
theorem twentieth (r : Nat) (s : Start) (days : List Bool) (h : elapsed s days = 19) :
    check ⟨some r, some (r + days.length), some s, some days⟩ = .timely := by
  simp [check, h]

theorem twenty_first (r : Nat) (s : Start) (days : List Bool) (h : elapsed s days = 20) :
    check ⟨some r, some (r + days.length), some s, some days⟩ = .overdue := by
  simp [check, h]

/-- 收件日计入，合成日历前 21 个自然日中有两天休息，随后连续上班。 -/
theorem examples :
    let prior := List.replicate 10 true ++ [false, false] ++ List.replicate 9 true
    check ⟨some 100, some 121, some .includeReceipt, some prior⟩ = .timely ∧
    check ⟨some 100, some 122, some .includeReceipt, some (prior ++ [true])⟩ = .overdue := by
  decide

end CnLaw.Semantics.PensionDeadline
