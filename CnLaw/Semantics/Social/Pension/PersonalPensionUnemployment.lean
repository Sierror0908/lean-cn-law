import CnLaw.Generated.Social.PersonalPensionWithdrawalNotice
import Std.Time.Date.PlainDate

/-!
人社部发〔2025〕39号第一条第（五）项。仅判断参加人是否满足这一项领取条件。
月份由经办记录按申请日向前核定，最近在前，每月一位，领取失业保险金为 true。
前 24 位对应申请日前两年，之后为更早历史。月界、补发归属或记录完整性未核实用 none。
-/

namespace CnLaw.Semantics.PersonalPensionUnemployment

open Std.Time (PlainDate)

def effectiveDay : PlainDate := ⟨2025, 9, 1, by decide⟩

inductive Outcome where
  | notInForce | needsReview | triggered | notTriggered
  deriving DecidableEq, Repr

def assess (day : PlainDate) (history : Option (List Bool)) : Outcome :=
  if day.toEpochDay.toInt < effectiveDay.toEpochDay.toInt then .notInForce
  else match history with
    | none => .needsReview
    | some months =>
      if months.length < 24 then .needsReview
      else if 12 ≤ (months.take 24).count true then .triggered else .notTriggered

theorem provision_pinned :
    CnLaw.Generated.PersonalPensionWithdrawalNotice.sec_1.hasPath [1, 5] = true ∧
    CnLaw.Generated.PersonalPensionWithdrawalNotice.statute.effectiveDate = "2025-09-01" := by
  decide

theorem before_effective_day (day : PlainDate) (history : Option (List Bool))
    (h : day.toEpochDay.toInt < effectiveDay.toEpochDay.toInt) :
    assess day history = .notInForce := by
  simp [assess, h]

theorem needs_review_iff (day : PlainDate) (history : Option (List Bool))
    (h : effectiveDay.toEpochDay.toInt ≤ day.toEpochDay.toInt) :
    assess day history = .needsReview ↔
      history = none ∨ ∃ months, history = some months ∧ months.length < 24 := by
  cases history <;> simp [assess, Nat.not_lt, Int.not_lt.mpr h]
  split <;> simp_all <;> split <;> simp_all

/-- 只要两年窗口完整，任何更早的领取月份均不影响本项。-/
theorem verified_window (day : PlainDate) (window older : List Bool)
    (h : effectiveDay.toEpochDay.toInt ≤ day.toEpochDay.toInt) (hw : window.length = 24) :
    assess day (some (window ++ older)) =
      if 12 ≤ window.count true then .triggered else .notTriggered := by
  simp [assess, Int.not_lt.mpr h, List.take_append_of_le_length (Nat.le_of_eq hw.symm),
    List.take_of_length_le (Nat.le_of_eq hw), hw]
  omega

theorem separated_periods (day : PlainDate) (left right older : List Bool) (gap : Nat)
    (h : effectiveDay.toEpochDay.toInt ≤ day.toEpochDay.toInt)
    (hw : left.length + gap + right.length = 24) :
    assess day (some ((left ++ List.replicate gap false ++ right) ++ older)) =
      if 12 ≤ left.count true + right.count true then .triggered else .notTriggered := by
  rw [verified_window day _ older h (by simp; omega)]
  simp [List.count_replicate]

theorem one_month_boundary (day : PlainDate) (left right older : List Bool)
    (h : effectiveDay.toEpochDay.toInt ≤ day.toEpochDay.toInt)
    (hw : left.length + 1 + right.length = 24) (hc : left.count true + right.count true = 11) :
    assess day (some ((left ++ [false] ++ right) ++ older)) = .notTriggered ∧
    assess day (some ((left ++ [true] ++ right) ++ older)) = .triggered := by
  rw [verified_window day _ older h (by simp; omega),
      verified_window day _ older h (by simp; omega)]
  simp
  omega

theorem zero_months (day : PlainDate) (older : List Bool)
    (h : effectiveDay.toEpochDay.toInt ≤ day.toEpochDay.toInt) :
    assess day (some (List.replicate 24 false ++ older)) = .notTriggered := by
  rw [verified_window day _ older h (by simp)]
  decide

/-- 两段领金之间停领一个月，另有十一个月未领。-/
def exampleHistory (extra : Bool) : List Bool :=
  List.replicate 7 true ++ [false] ++ List.replicate 4 true ++ [extra] ++ List.replicate 11 false

theorem acceptance_examples :
    assess effectiveDay (some (exampleHistory true)) = .triggered ∧
    assess effectiveDay (some (exampleHistory false)) = .notTriggered ∧
    assess effectiveDay (some (exampleHistory false ++ [true])) = .notTriggered ∧
    assess effectiveDay (some (List.replicate 23 true)) = .needsReview ∧
    assess ⟨2025, 8, 31, by decide⟩ (some (exampleHistory true)) = .notInForce := by
  decide

end CnLaw.Semantics.PersonalPensionUnemployment
