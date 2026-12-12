import Std

/-!
沪人社规〔2024〕4号六（三）、十三。只核算上海城乡居保当年一笔已核定的缴费，
假定没有其他余额、补贴、收支，留存至自然年末。年度记账利率由外部核定。
-/
namespace CnLaw.Semantics.ShanghaiResidentPensionInterest

/-- 年利率以百万分之一为单位；折月后用同一分母表示利息和本息，单位为分。 -/
def scale : Nat := 12 * 1_000_000

structure Settlement where
  months : Nat
  interestNum : Nat
  totalNum : Nat
  deriving DecidableEq, Repr

/-- 最终储存额只进位一次，分以下精度保留至此。 -/
def roundToJiaoFen (num : Nat) : Nat :=
  (num + (10 * scale - 1)) / (10 * scale) * 10

def Settlement.storedFen (s : Settlement) : Nat := roundToJiaoFen s.totalNum

private def accrue (fen ratePPM months : Nat) : Settlement :=
  let interest := fen * ratePPM * months
  ⟨months, interest, fen * scale + interest⟩

/-- 记账年月和缴费额均取经办记录，不推定缴费日即记账日。 -/
structure Facts where
  confirmedShanghaiResidentScheme : Option Bool
  year : Option Nat
  month : Option Nat
  contributionFen : Option Nat
  ratePPM : Option Nat

/-- 版本需覆盖记账月至当年末。2029 年跨越有效期的结算留待核对后续规定。 -/
def eligible (y m fen : Nat) : Prop :=
  (2024 < y ∨ (y = 2024 ∧ 5 ≤ m)) ∧ y ≤ 2028 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 0 < fen

instance (y m fen : Nat) : Decidable (eligible y m fen) := by
  unfold eligible
  infer_instance

def settle : Facts → Option Settlement
  | ⟨some true, some y, some m, some fen, some rate⟩ =>
    if eligible y m fen then some (accrue fen rate (12 - m)) else none
  | _ => none

theorem pending_iff (f : Facts) :
    settle f = none ↔
      ¬ ∃ y m fen rate, f = ⟨some true, some y, some m, some fen, some rate⟩ ∧
        eligible y m fen := by
  rcases f with ⟨(_|(_|_)), (_|y), (_|m), (_|fen), (_|rate)⟩ <;> simp [settle]

theorem next_month (y m fen rate : Nat) (h : eligible y m fen) :
    settle ⟨some true, some y, some m, some fen, some rate⟩ =
      some ⟨12 - m, fen * rate * (12 - m), fen * scale + fen * rate * (12 - m)⟩ ∧
    m + (12 - m) = 12 ∧ 12 - m ≤ 11 := by
  simp only [settle, ite_eq_left h, accrue]
  unfold eligible at h
  exact ⟨trivial, by omega, by omega⟩

theorem december (y fen rate : Nat) (h : eligible y 12 fen) :
    settle ⟨some true, some y, some 12, some fen, some rate⟩ =
      some ⟨0, 0, fen * scale⟩ := by
  simp [settle, h, accrue]

theorem zero_rate (y m fen : Nat) (h : eligible y m fen) :
    settle ⟨some true, some y, some m, some fen, some 0⟩ =
      some ⟨12 - m, 0, fen * scale⟩ := by
  simp [settle, h, accrue]

theorem version_window (fen : Nat) (h : 0 < fen) :
    ¬ eligible 2024 4 fen ∧ eligible 2024 5 fen ∧ eligible 2028 12 fen ∧
    ¬ eligible 2029 1 fen := by
  unfold eligible
  omega

theorem full_year (fen rate : Nat) :
    (accrue fen rate 12).interestNum * 1_000_000 = fen * rate * scale := by
  simp [accrue, scale, Nat.mul_assoc]

theorem rounding_least (n : Nat) :
    roundToJiaoFen n % 10 = 0 ∧ n ≤ roundToJiaoFen n * scale ∧
      ∀ j : Nat, n ≤ j * 10 * scale → roundToJiaoFen n ≤ j * 10 := by
  unfold roundToJiaoFen scale
  exact ⟨by omega, by omega, fun j h => by omega⟩

theorem rounding_edges (j : Nat) :
    roundToJiaoFen (j * 10 * scale) = j * 10 ∧
    roundToJiaoFen ((j * 10 + 1) * scale) = (j + 1) * 10 := by
  unfold roundToJiaoFen scale
  omega

/-- 假设年利率 3.01%，非公布利率。 -/
theorem september_example :
    let s : Settlement := ⟨3, 602 * scale, 80_602 * scale⟩
    settle ⟨some true, some 2026, some 9, some 80_000, some 30_100⟩ = some s ∧
      s.storedFen = 80_610 := by decide

end CnLaw.Semantics.ShanghaiResidentPensionInterest
