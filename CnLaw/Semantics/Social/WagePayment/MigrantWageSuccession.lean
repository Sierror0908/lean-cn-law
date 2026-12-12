import Lean

/-!
《保障农民工工资支付条例》（国务院令第 724 号，2020 年 5 月 1 日起施行）
第 21 条。限于已确认适用本条例的用人单位合并或分立，逐人逐笔核验清偿方案。
-/

namespace CnLaw.Semantics.MigrantWageSuccession

inductive Decision where
  | noArrears
  | needsReview
  | clearBefore (fen : Nat)
  | successorMayClear (fen : Nat)
  deriving DecidableEq, Repr

/-- 以分计的欠薪、与该农民工就该方案书面协商一致、拟清偿的用人单位在
合并或分立后承继原单位权利和义务，均为外部核定事实。仅口头约定或单方
书面通知均为 some false。none 表示未查明。只判断该方案能否适用例外。 -/
def assess (arrears : Option Nat) (writtenAgreement successor : Option Bool) : Decision :=
  match arrears with
  | none => .needsReview
  | some 0 => .noArrears
  | some (n + 1) =>
    match writtenAgreement, successor with
    | some false, _ | _, some false => .clearBefore (n + 1)
    | some true, some true => .successorMayClear (n + 1)
    | _, _ => .needsReview

variable (amount : Option Nat) (agreement successor : Option Bool)

theorem no_arrears_iff :
    assess amount agreement successor = .noArrears ↔ amount = some 0 := by
  rcases amount with _ | (_ | n) <;> rcases agreement with _ | (_ | _) <;>
    rcases successor with _ | (_ | _) <;> simp [assess]

theorem clear_before_iff (fen : Nat) :
    assess amount agreement successor = .clearBefore fen ↔
      amount = some fen ∧ 0 < fen ∧ (agreement = some false ∨ successor = some false) := by
  rcases amount with _ | (_ | n) <;> rcases agreement with _ | (_ | _) <;>
    rcases successor with _ | (_ | _) <;> simp [assess] <;> omega

theorem successor_may_clear_iff (fen : Nat) :
    assess amount agreement successor = .successorMayClear fen ↔
      amount = some fen ∧ 0 < fen ∧ agreement = some true ∧ successor = some true := by
  rcases amount with _ | (_ | n) <;> rcases agreement with _ | (_ | _) <;>
    rcases successor with _ | (_ | _) <;> simp [assess] <;> omega

theorem needs_review_iff :
    assess amount agreement successor = .needsReview ↔
      amount = none ∨ (amount ≠ some 0 ∧ agreement ≠ some false ∧
        successor ≠ some false ∧ (agreement = none ∨ successor = none)) := by
  rcases amount with _ | (_ | n) <;> rcases agreement with _ | (_ | _) <;>
    rcases successor with _ | (_ | _) <;> simp [assess]

theorem oral_only (n : Nat) :
    assess (some (n + 1)) (some false) successor = .clearBefore (n + 1) := rfl

theorem one_fen :
    assess (some 1) agreement successor = .successorMayClear 1 ↔
      agreement = some true ∧ successor = some true := by
  simp [successor_may_clear_iff]

example : assess (some 3_000_000) (some false) (some true) = .clearBefore 3_000_000 := rfl
example : assess (some 3_000_000) (some true) (some true) = .successorMayClear 3_000_000 := rfl

end CnLaw.Semantics.MigrantWageSuccession
