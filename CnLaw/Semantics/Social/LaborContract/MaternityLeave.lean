/-!
# 《女职工劳动保护特别规定》第七条第一款

国务院令第 619 号，2012 年 4 月 28 日公布施行。见 corpus/women_workers_protection.md 第 29 行。
仅计算已确认适用本款的生育产假。婴儿数限同一次生育，难产由外部认定。
不计算第二款流产假、地方延长假或生育津贴。
-/

namespace CnLaw.Semantics.MaternityLeave

/-- 以首名婴儿为基准，难产按次增加，多胞胎按额外婴儿数增加。 -/
def totalDays (infants : Nat) (difficult : Bool) : Option Nat :=
  match infants with
  | 0 => none
  | extra + 1 => some (98 + (if difficult then 15 else 0) + 15 * extra)

/-- 仅分配本款内的产前份额。超出 15 天时不推断其他休假依据。 -/
def remainingDays (infants : Nat) (difficult : Bool) (prenatal : Nat) : Option Nat :=
  if prenatal ≤ 15 then (totalDays infants difficult).map (· - prenatal) else none

theorem total_none_iff (n : Nat) (d : Bool) :
    totalDays n d = none ↔ n = 0 := by
  cases n <;> simp [totalDays]

theorem remaining_none_iff (n p : Nat) (d : Bool) :
    remainingDays n d p = none ↔ n = 0 ∨ 15 < p := by
  unfold remainingDays
  split <;> simp [total_none_iff] <;> omega

theorem singleton (d : Bool) :
    totalDays 1 d = some (if d then 113 else 98) := by
  cases d <;> rfl

/-- 任意正婴儿数下，难产只增加一次 15 天。 -/
theorem difficult_adds_fifteen (extra : Nat) :
    totalDays (extra + 1) true = (totalDays (extra + 1) false).map (· + 15) := by
  simp [totalDays]
  omega

theorem additional_infant (extra : Nat) (d : Bool) :
    totalDays (extra + 2) d = (totalDays (extra + 1) d).map (· + 15) := by
  simp [totalDays, Nat.mul_succ, Nat.add_assoc]

/-- 产前份额仅从基础 98 天中扣除，两项增量完整保留。 -/
theorem prenatal_within_base (extra p : Nat) (d : Bool) (hp : p ≤ 15) :
    remainingDays (extra + 1) d p =
      some ((98 - p) + (if d then 15 else 0) + 15 * extra) := by
  simp [remainingDays, hp, totalDays]
  omega

theorem prenatal_conservation (extra p : Nat) (d : Bool) (hp : p ≤ 15) :
    (remainingDays (extra + 1) d p).map (p + ·) = totalDays (extra + 1) d := by
  rw [prenatal_within_base extra p d hp]
  simp [totalDays]
  omega

theorem twins :
    totalDays 2 false = some 113 ∧ totalDays 2 true = some 128 ∧
    remainingDays 2 true 15 = some 113 := by decide

end CnLaw.Semantics.MaternityLeave
